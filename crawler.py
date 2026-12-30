"""V24-public: persistent watchlist, linked project evidence, iterative three-pass institutional crawl."""
import json
import hashlib
import csv, os, re, sqlite3, time, datetime, requests
import tempfile, zipfile
from pathlib import Path
from urllib.parse import urlsplit, urlunsplit, parse_qsl, urlencode
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from bs4 import BeautifulSoup
import urllib.robotparser
from functools import lru_cache
import threading
import html
import subprocess
from urllib.parse import urljoin
from email.utils import parsedate_to_datetime
UA = 'AcademicVacancyResearchBot/23.0'
STOP = time.monotonic() + int(os.getenv('CRAWL_SECONDS', '18000'))
TOPIC = re.compile('molecular dynamics|atomistic|molecular simulat|computational chem|nanofluid|interfacial water|machine.learning potential|free.energy|computational materials|electronic structure|molecular model', re.I)
PHD = re.compile('predoctoral|doctorando|dottorato|\\bphd\\b|doctoral|doctorat|doktorand|promovendus', re.I)
OPEN = re.compile('apply|application|deadline|closing date|bewerbung|vacanc|position|recruit', re.I)
FUND = re.compile('salary|stipend|funded|scholarship|studentship|employment contract|doctoral contract', re.I)
LOCK = threading.Lock()
HOSTS = {}
HOST_COOLDOWN = {}
REGIONAL_NAMES = set()

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
LINKS = {}
SOURCE_OFFICIAL = {}
LINK_LOCK = threading.Lock()
RELEVANT = re.compile('phd|doctoral|doctorat|doktor|vacanc|career|jobs|recruit|stellen|emploi|positions|pagination|next page|research group|department|faculty|school|chemistry|physics|materials|biology|biotech|chemical engineering|laborator|wissenschaft|recherche|stellenangebot|vacature|ledig', re.I)

@lru_cache(maxsize=1024)
def robots(origin):
    try:
        r = requests.get(origin + '/robots.txt', headers={'User-Agent': UA}, timeout=(4, 8))
        p = urllib.robotparser.RobotFileParser()
        if r.status_code == 404:
            p.parse([])
            return p
        if r.status_code == 200:
            p.parse(r.text.splitlines())
            return p
    except requests.RequestException:
        pass
    return None

@lru_cache(maxsize=180000)
def canonical(url):
    try: p = urlsplit(url)
    except (ValueError,TypeError): return None
    try:
        if p.port not in (443,None):return None
    except ValueError:return None
    if p.scheme != 'https' or not p.hostname or p.username or p.password or '\\' in p.netloc:
        return None
    if re.search(r'mailto:|@|%40|/login(?:/|$)|/logout(?:/|$)|/weblogin|/saml|/oauth|/realms/|/auth(?:/|$)', p.path, re.I):
        return None
    q = [(k, v) for k, v in parse_qsl(p.query, keep_blank_values=True) if not k.lower().startswith('utm_') and k.lower() not in ('fbclid', 'gclid','sessionid','jsessionid','sid')]
    return urlunsplit((p.scheme, p.netloc.lower().removesuffix(':443'), p.path or '/', urlencode(q), ''))

def clean_rows(rows):
    for name, url, title, snippet in rows:
        u = canonical(url)
        if u:
            yield (name, u, title, snippet)

def isolate_text(soup):
    jobs = []

    def walk(x):
        if isinstance(x, list):
            for v in x:
                walk(v)
        elif isinstance(x, dict):
            t = x.get('@type', [])
            if 'JobPosting' in ([t] if isinstance(t, str) else t if isinstance(t,list) else []):
                jobs.append(x)
            if '@graph' in x:
                walk(x['@graph'])
    for tag in soup.select('script[type="application/ld+json"]'):
        try:
            walk(json.loads(tag.get_text()))
        except (ValueError, TypeError):
            pass
    for e in soup.select('nav,footer,header,script,style,aside,[role=navigation]'):
        e.decompose()
    for e in list(soup.find_all(True)):
        if e.parent is None or e.attrs is None:
            continue
        attrs = str(e.get('id', '')) + ' ' + ' '.join(e.get('class', []))
        if re.search('related[-_ ]|recommended[-_ ]|similar[-_ ]|other[-_ ](?:jobs|vacancies)|job[-_ ]recommend|cookie[-_ ]', attrs, re.I):
            e.decompose()
    main = soup.select_one('main, article, [role=main]') or soup
    lines = []
    for line in main.stripped_strings:
        if re.match('^(?:related (?:jobs|vacancies|news)|similar (?:jobs|vacancies)|other (?:jobs|vacancies)|recommended (?:jobs|vacancies)|read more news|you may also (?:like|be interested))\\s*[:.]?$', line, re.I):
            break
        lines.append(line)
    text = '\n'.join(lines)
    if len(jobs) == 1 and jobs[0].get('description'):
        j = jobs[0]
        text = BeautifulSoup(str(j['description']), 'html.parser').get_text('\n', strip=True)
        for k in ('validThrough', 'datePosted', 'baseSalary', 'employmentType', 'qualifications', 'educationRequirements'):
            if j.get(k):
                text += '\n' + ('Application deadline' if k == 'validThrough' else k) + ': ' + str(j[k])
    return text

def feed_links(raw,current,name):
    """Extract public RSS/Atom job links. Feed summaries are discovery only."""
    from xml.etree import ElementTree as ET
    if len(raw)>3_000_000:return None
    try:root=ET.fromstring(raw)
    except ET.ParseError:return None
    tag=lambda e:e.tag.rsplit('}',1)[-1].lower()
    if tag(root) not in ('rss','feed','rdf'):return None
    rows=[];official=[]
    for item in (e for e in root.iter() if tag(e) in ('item','entry')):
        if len(rows)+len(official)>=100:break
        title=next((' '.join((e.text or '').split()) for e in item if tag(e)=='title'),'')
        if not title or not plausible(title,current):continue
        for link in (e for e in item if tag(e)=='link'):
            if link.get('rel','alternate') not in ('alternate',''):continue
            u=canonical(urljoin(current,link.get('href') or (link.text or '').strip()))
            if not u:continue
            org=owner_of(u) if name in SOURCE_SEEDS else None
            if org:official.append((org,u,title,'aggregator source link'))
            if allowed_host(name,urlsplit(u).hostname,urlsplit(current).hostname):
                rows.append((name,u,title,'linked project candidate'))
            break
    return rows,official

def direct_fetch(item):
    name, url = item
    stamp = now()
    current = url
    try:
        for _ in range(5):
            if time.monotonic() >= STOP:
                return (name, url, stamp, 'not_attempted', 'budget', '')
            p = urlsplit(current)
            origin = p.scheme + '://' + p.netloc
            with LOCK:
                lock = HOSTS.setdefault(p.hostname, threading.Lock())
            with lock:
                if HOST_COOLDOWN.get(p.hostname,0) > time.monotonic():
                    return (name,url,stamp,"rate_limited","host cooldown after HTTP 429 or 503","")
                rp = robots(origin)
                if rp is None:return (name,url,stamp,'blocked','robots unavailable: '+current,'')
                if not rp.can_fetch(UA, current):
                    return (name, url, stamp, 'blocked', 'robots disallowed: ' + current, '')
                delay=max(1,rp.crawl_delay(UA) or rp.crawl_delay('*') or 1)
                if delay>20 or time.monotonic()+delay+17>=STOP:
                    return (name,url,stamp,'blocked','crawl-delay exceeds safe per-request runtime budget; not retrieved','')
                r = requests.get(current, headers={'User-Agent': UA}, timeout=(5, 12), allow_redirects=False)
                time.sleep(delay)
                if r.status_code == 429 or (r.status_code == 503 and r.headers.get('Retry-After')):
                    HOST_COOLDOWN[p.hostname]=STOP
                    return (name,url,stamp,'rate_limited','HTTP '+str(r.status_code)+'; host paused for this run','')
            if r.is_redirect:
                dest = urljoin(current, r.headers['Location'])
                if not canonical(dest) or not allowed_host(name,urlsplit(dest).hostname,urlsplit(url).hostname):
                    return (name, url, stamp, 'redirect_external', dest, '')
                current = dest
                continue
            r.raise_for_status()
            if 'pdf' in r.headers.get('Content-Type', '').lower() or r.content.startswith(b'%PDF'):
                if len(r.content) > 15000000:
                    return (name, url, stamp, 'unsupported', 'PDF exceeds 15 MB', '')
                result = subprocess.run(['pdftotext', '-layout', '-', '-'], input=r.content, capture_output=True, timeout=20)
                body = result.stdout.decode('utf-8', 'replace')
                return (name, url, stamp, 'ok' if result.returncode == 0 and len(body.strip()) >= 150 else 'thin_content', 'PDF text extraction', body)
            mime=r.headers.get('Content-Type','').lower()
            if 'xml' in mime or 'rss' in mime or 'atom' in mime:
                found=feed_links(r.content,current,name)
                if found is not None:
                    discovered,external=found
                    with LINK_LOCK:
                        LINKS[name,url]=discovered
                        if external:SOURCE_OFFICIAL.setdefault((name,url),[]).extend(external)
                    return name,url,stamp,'ok','public feed; '+str(len(discovered)+len(external))+' doctoral links','TITLE: Recruitment feed listing\nFeed items are secondary discovery links. Each vacancy requires a separate official check.'
            if 'html' not in mime:
                return (name, url, stamp, 'unsupported', r.headers.get('Content-Type', ''), '')
            soup = BeautifulSoup(r.content, 'html.parser',from_encoding=r.encoding if r.encoding and r.encoding.lower()!='iso-8859-1' else None)
            heading = soup.select_one('main h1, article h1, h1')
            actual_title = heading.get_text(' ', strip=True) if heading else ''
            if not actual_title or GENERIC.fullmatch(actual_title):
                candidates=[h.get_text(' ',strip=True) for h in soup.select('h1,h2') if JOBTITLE.search(h.get_text(' ',strip=True))]
                if len(set(candidates))==1 and OFFER_LINK.search(unquote(current)):actual_title=candidates[0]
            structured = list(structured_links(soup,current))
            if not actual_title or actual_title.lower() in ('job offer','job details','vacancy','job description'):
                specific=structured_job_title(soup)
                if specific:actual_title=specific
            discovered = []
            for feed in soup.select('link[href][type]'):
                if not re.search(r'application/(?:rss|atom)\+xml',feed.get('type',''),re.I):continue
                dest=canonical(urljoin(current,feed['href']))
                if dest and allowed_host(name,urlsplit(dest).hostname,urlsplit(url).hostname):
                    discovered.append((name,dest,'Public vacancy feed','feed discovery'))
            pagination_links=[(a['href'],'Next page') for a in soup.select('link[rel~=next][href],a[rel~=next][href]')]
            for href,label in [(a['href'],a.get_text(' ',strip=True)) for a in soup.select('a[href]')]+structured+pagination_links:
                try:dest=canonical(urljoin(current,href))
                except (ValueError,TypeError):continue
                if not dest:continue
                dp = urlsplit(dest)
                if name in SOURCE_SEEDS and not NOISE.search(label+' '+dp.path):
                    org=owner_of(dest)
                    if org and (OFFER_LINK.search(unquote(dest)) or regional_project_path(dest) or (plausible(label,dest) and RECRUIT.search(dest+' '+label))) and not NEGROLE.search(label+' '+dp.path.replace('-',' ')):
                        with LINK_LOCK: SOURCE_OFFICIAL.setdefault((name,url),[]).append((org,dest,label or actual_title,'aggregator source link'))
                if name in REGISTRY and (collective_title(actual_title) or RECRUIT.search(current+' '+actual_title)) and len(label)>18 and not NOISE.search(dest+' '+label) and not NEGROLE.search(label) and (TOPIC.search(label) or JOBTITLE.search(label) or PROJECT_DETAIL.search(dp.path)) and allowed_host(name,dp.hostname,urlsplit(url).hostname):
                    discovered.append((name,dest,label,'linked project candidate'))
                if dp.scheme == 'https' and dp.hostname and allowed_host(name,dp.hostname,urlsplit(url).hostname) and (dest != current) and (RELEVANT.search(label + ' ' + dp.path) or directory_candidate(dest,label) or listing_link_kind(dest,label) or source_link_kind(name,dest,label) or support_kind(dest,label) or (name in REGIONAL_NAMES and re.search(r'scholarship|doctoral|research.project|financial.aid|graduate.admission',label+' '+dp.path,re.I))) and (not re.search('\\.(jpg|png|zip|docx|mp4)$', dp.path, re.I)):
                    discovered.append((name, dest, label, ''))
            published = [tag.get('content','') for tag in soup.select('meta[property="article:published_time"],meta[itemprop="datePublished"]')]
            # Do not mistake modification dates or a website copyright year for publication.
            publication = next((v[:10] for v in published if re.match(r'^20\d{2}-\d{2}-\d{2}',v)), '')
            body = 'TITLE: ' + actual_title + '\n' + isolate_text(soup)
            body = trim_advertisement(body,actual_title)
            if publication and doctoral_heading(actual_title) and not collective_title(actual_title):
                body += '\nAdvertisement publication date: ' + publication
            for raw in re.findall(r'https://[^\s<>"]+',body):
                dest=canonical(raw.rstrip('.,);]'))
                if dest and support_kind(dest,'') and allowed_host(name,urlsplit(dest).hostname,urlsplit(url).hostname):
                    discovered.append((name,dest,'project or application document URL',''))
            with LINK_LOCK:
                LINKS[name, url] = list(dict.fromkeys(discovered))
            if len(body) < 150:
                return (name, url, stamp, 'thin_content', current, '')
            return (name, url, stamp, 'ok', f'HTTP {r.status_code}; final={current}; chars={len(body)}', body)
        return (name, url, stamp, 'redirect_loop', current, '')
    except Exception as e:
        return (name, url, stamp, 'error', str(e)[:500], '')

def fetch(item):
    return direct_fetch(item)

# Dates are tied to application labels, not arbitrary event or start dates.
MONTHS = {
 'jan':1,'january':1,'januari':1,'januar':1,'janvier':1,
 'feb':2,'february':2,'februari':2,'februar':2,'février':2,'fevrier':2,
 'mar':3,'march':3,'maart':3,'märz':3,'maerz':3,'mars':3,
 'apr':4,'april':4,'avril':4,'may':5,'mei':5,'mai':5,
 'jun':6,'june':6,'juni':6,'juin':6,'jul':7,'july':7,'juli':7,'juillet':7,
 'aug':8,'august':8,'augustus':8,'août':8,'aout':8,
 'sep':9,'sept':9,'september':9,'septembre':9,
 'oct':10,'october':10,'oktober':10,'octobre':10,
 'nov':11,'november':11,'novembre':11,'dec':12,'dez':12,'december':12,'dezember':12,'décembre':12,'decembre':12,'enero':1,'febrero':2,'marzo':3,'abril':4,'mayo':5,'junio':6,'julio':7,'agosto':8,'septiembre':9,'octubre':10,'noviembre':11,'diciembre':12,'gennaio':1,'febbraio':2,'maggio':5,'giugno':6,'luglio':7,'settembre':9,'ottobre':10,'novembre':11,'dicembre':12,'januari':1,'februari':2,'mars':3,'april':4,'maj':5,'juni':6,'juli':7,'augusti':8,'oktober':10,'december':12}
DATE_TOKEN = re.compile(r'(?<!\d)(?:20\d{2}-\d{2}-\d{2}|\d{1,2}[./-]\d{1,2}[./-]20\d{2}|\d{1,2}(?:st|nd|rd|th)?[. ]+[^\W\d_]+[., ]+20\d{2}|[^\W\d_]+[. ]+\d{1,2}(?:st|nd|rd|th)?[,]? +20\d{2})(?!\d)',re.I)
DEADLINE_LABEL = re.compile(r'application\s+(?:deadline|closes?|closing date|end date)|last(?: date for)? application date|last date to apply|closing date|submission is possible until|apply (?:for (?:this|the) (?:position|vacancy) )?(?:no later than|at least until|on or before|before|by|until)|applications? (?:must be (?:received|submitted) (?:by|before)|close[sd]? (?:on|at)?|(?:are )?accepted until)|deadline(?: for applications)?|solliciteer uiterlijk|uiterste sollicitatiedatum|solliciteren tot|bewerbungsfrist|bewerbungsschluss|date limite(?: de candidature)?|clôture des candidatures|fecha l[ií]mite(?: de solicitud)?|plazo de presentaci[oó]n(?: de solicitudes)?|scadenza(?: del bando)?|sista ans[oö]kningsdag|ans[oö]kningsfrist|hakuaika p[aä][aä]ttyy',re.I)
CLOSED = re.compile(r'applications? (?:are|have been) closed|this (?:vacancy|position) (?:is|has been) (?:closed|filled)|no longer accepting applications|vacancy (?:has expired|is no longer available)|position has been filled',re.I)
# Explicit advertisement status and expiry notices, not a generic "closed" word.
CLOSED=re.compile(CLOSED.pattern+r'|\b(?:vacancy|job|application|advertisement|offer)?\s*status\s*[:：]\s*(?:closed|expired|filled|inactive|archived)\b|\b(?:recruitment|application period|call for applications)\s+(?:is|has been|has)\s+(?:closed|ended|expired)\b|募集終了|応募終了|受付終了|招聘结束|报名结束|申请已截止|已截止',re.I)

ROLE = re.compile(r'(?i)\b(?:phd|doctoral|doctorat|doktorand|promovendus)\s+(?:position|candidate|student|vacanc|researcher|fellow|project|studentship)|\b(?:position|vacancy)\s+(?:as|for)\s+(?:a\s+)?(?:phd|doctoral)')
def parse_date(value):
    value=value.strip().lower()
    try:
        if re.fullmatch(r'20\d{2}-\d{2}-\d{2}',value):
            return datetime.date.fromisoformat(value)
        if re.fullmatch(r'\d{1,2}[./-]\d{1,2}[./-]20\d{2}',value):
            d,m,y=map(int,re.split(r'[./-]',value))
            # Ambiguous slash dates are not guessed.
            if '/' in value and d<=12 and m<=12: return None
            return datetime.date(y,m,d)
        v=re.sub(r'(?<=\d)(st|nd|rd|th)\b','',value)
        a,b,y=re.split(r'[., ]+',v)
        if a.isdigit(): return datetime.date(int(y),MONTHS[b],int(a))
        return datetime.date(int(y),MONTHS[a],int(b))
    except (ValueError,KeyError,TypeError): return None
DEADLINE_LABEL=re.compile(DEADLINE_LABEL.pattern+r'|deadline for applicants|applications? due|application period ends|apply no later than|applications? (?:are )?due (?:on|by)|応募締切|応募期限|募集締切|出願締切|申請締切|申请截止(?:日期|时间)?|报名截止(?:日期|时间)?|截止日期|報名截止|申請截止',re.I)

def deadline_details(body):
    text=' '.join(body.split())
    # Archived English-language PDF ads sometimes put a clock between day and year.
    text=re.sub(r'(\d{1,2}),?\s+\d{1,2}[.:]\d{2}\s*(?:am|pm)\s+(20\d{2})',r'\1 \2',text,flags=re.I)
    text=re.sub(r'(\d{1,2})\s+de\s+([A-Za-zÀ-ÿ]+)\s+de\s+(20\d{2})',r'\1 \2 \3',text,flags=re.I)
    # Local-language numeric dates are converted only when the ordering is explicit.
    text=re.sub(r'(20\d{2})\s*年\s*(\d{1,2})\s*月\s*(\d{1,2})\s*日?',lambda m:f'{m[1]}-{int(m[2]):02d}-{int(m[3]):02d}',text)
    text=re.sub(r'(?<!\d)(20\d{2})[/.](\d{1,2})[/.](\d{1,2})(?!\d)',lambda m:f'{m[1]}-{int(m[2]):02d}-{int(m[3]):02d}',text)
    # Date ranges with the year only on the final day (explicitly application period).
    dates={}
    for m in re.finditer(r'\b(?:application|submission) period\s*(?:will be|is|:|from)?\s*(\d{1,2})(?:st|nd|rd|th)?\s*(?:to|[-–—])\s*(\d{1,2})(?:st|nd|rd|th)?\s*(?:of\s+)?([^\W\d_]+)\s+(20\d{2})\b',text,re.I):
        try:
            d=datetime.date(int(m[4]),MONTHS[m[3].lower()],int(m[2]))
            dates[str(d)]=m.group()
        except (ValueError,KeyError):pass
    for m in DEADLINE_LABEL.finditer(text):
        tail=text[m.end():m.end()+100]
        d=DATE_TOKEN.search(tail)
        if not d or d.start()>55: continue
        prefix=tail[:d.start()]
        if re.search(r'(?:mobility rule|preceding|starting date|start date|interview|years? immediately|months? immediately|date posted|publication date)',prefix,re.I): continue
        # A label followed by unrelated prose is weaker than an immediate date.
        if len(prefix.split())>7: continue
        date=parse_date(d.group())
        if date: dates[str(date)]=text[max(0,m.start()-15):m.end()+d.end()+35]
    return ('; '.join(sorted(dates)) or 'unknown',list(dates.values()))
def strict_deadline(body): return deadline_details(body)[0]
def classify(body,title,url=''):
    if CLOSED.search(body): return None
    d,ev=deadline_details(body)
    today=str(datetime.datetime.now(datetime.timezone.utc).date())
    if d!='unknown' and all(x<today for x in d.split('; ')): return None
    text=' '.join(body.split())
    return (d,' | '.join(evidence(r'fully funded|salary|stipend|employment contract|scholarship|100\s*%\s*employment',text)) or 'unknown','multiple dates; manual review' if ';' in d else 'unverified candidate')
# Explicit concept rubric; points are heuristic, not verified eligibility.
def load_match_rules():
    """Private scoring rubric supplied by the repository's owner."""
    try:
        rules = json.loads(os.environ["MATCH_RULES_JSON"])
        required = {"topic", "methods", "academic", "experience", "desirable"}
        if not isinstance(rules, dict) or set(rules) != required:
            raise ValueError
        total = 0
        for weight, patterns in rules.values():
            if type(weight) is not int or weight <= 0 or not patterns:
                raise ValueError
            total += weight
            for points, pattern in patterns:
                if type(points) is not int or not 0 <= points <= weight or not isinstance(pattern, str):
                    raise ValueError
                re.compile(pattern)
        if total != 100:
            raise ValueError
        return rules
    except Exception:
        raise SystemExit("MATCH_RULES_JSON missing or invalid; refusing to run.") from None

RULES = load_match_rules()

def evidence(pattern, text):
    return [text[max(0,m.start()-65):min(len(text),m.end()+100)] for m in list(re.finditer(pattern,text,re.I))[:5]]

def assess(body, title, url, candidate):
    return extra_assessment(assess_base(body,title,url,candidate),body,url)

def assess_base(body, title, url, candidate):
    text = ' '.join(body.split())
    heading = body.split('\n',1)[0].removeprefix('TITLE: ').strip() if body.startswith('TITLE: ') else title
    # Restrict topic and methods to the research section when recognizable.
    research = re.split(r'\b(?:job requirements|what we ask of you|what we offer|this is what we offer you|your profile|application procedure)\b',text, maxsplit=1,flags=re.I)[0]
    start=re.search(r'\b(?:project background|project description|description of (?:the )?project|research project description|what are you going to do\?|your tasks|main tasks|assignment|research objectives)\s*[:–-]?',research,re.I)
    if start and len(research)-start.end()>180:
        research=heading+' '+research[start.end():]
    requirements=''
    for match in re.finditer(r'\b(?:job requirements|what we ask of you|your profile|selection criteria|requirements for applicants|required qualifications|desired qualifications|qualifications and skills|your qualifications|candidate profile)\b',text,re.I):
        block=re.split(r'\b(?:what we offer|this is what we offer|our offer|conditions of employment|employment conditions|application procedure|how to apply|application should include|about the university|contact information)\b',text[match.end():match.end()+3500],1,flags=re.I)[0]
        if len(block)>50:requirements+=' '+block
    scores = {}
    for category,(weight,rules) in RULES.items():
        scope = research if category in ('topic','methods','experience') else text
        hits = [(points,evidence(pattern,scope)) for points,pattern in rules]
        points, snippets = next(((points,ev) for points,ev in hits if ev),(0,[]))
        # Explicit project requirements can establish method compatibility,
        # including optional skills. Do not infer experience with an unnamed method.
        source='research or advertisement' if points else 'no evidence'
        if category=='methods' and requirements:
            options=[(p,evidence(pattern,requirements)) for p,pattern in rules]
            q,ev=max(((p,ev) for p,ev in options if ev),default=(0,[]),key=lambda a:a[0])
            if q>points:points,snippets,source=q,ev,'explicit requirements section'
        scores[category] = {'points':points,'maximum':weight,'evidence':snippets,'scope':source}
    # AI development is not equivalent to applying molecular simulation.
    if re.search(r'\bAI for Science\b|protein engineering',heading,re.I):
        scores['topic']['points'] = min(12,scores['topic']['points'])
    gaps = evidence(r'(?:demonstrable background in machine learning|expertise in (?:the development of )?deep learning|density functional theory|\bDFT\b|ab initio|PyTorch|TensorFlow|topological data analysis)',text)
    docs = {}
    doc_section=re.search(r'(?:following (?:required )?documents|documents to your application|application (?:documents|package)|application should include|application must include|submit the following|include the following|attach the following)[\s:]+',text,re.I) or re.search(r'(?:how to apply|application procedure|to apply)[\s:]+',text,re.I)
    shared_marker=text.find('Shared programme application requirements:')
    doc_scope=text[shared_marker:shared_marker+4500] if shared_marker>=0 else text[doc_section.start():doc_section.start()+3500] if doc_section else text
    for label,pattern in {'CV':r'curriculum vitae|\bCV\b|résumé|narrative CV','cover letter':r'cover letter|motivation letter','transcripts':r'transcripts?|academic records|marks reports?|grade reports?|records of grades|course grades','diploma':r'diplomas?|(?:academic )?degrees? certificates?|certificate copies of any academic degrees','references':r'referees|references?|recommendation letters?','language certificate':r'IELTS|TOEFL|language certificate|English (?:B2|proficiency)','publication list':r'publication list|list of publications','mobility declaration':r'mobility declaration|mobility form|proof of (?:address|residence)|mobility rule compliance','research proposal':r'research proposal|project idea|research statement|understanding of the research project|short essay','writing sample':r'writing sample|sample of (?:your )?(?:original )?scientific writing|thesis abstract|abstract of your MSc thesis|representative publication'}.items():
        docs[label] = evidence(pattern,doc_scope)
    funding = evidence(r'fully funded|gross monthly salary|employment contract|stipend|scholarship|100\s*%\s*employment|full.time employment|salary of|gross per month|salary range|baseSalary|tuition fees',text)
    negative = evidence(r'not (?:fully )?funded|self.funded|unfunded|funding is not guaranteed|subject to funding|must secure (?:your own )?funding|home fees only|international fee difference|(?:funding|fully funded|studentship|scholarship).{0,55}(?:UK home|home (?:fee|student)|domestic applicants?)|(?:only|restricted|limited) (?:to |for )?(?:UK|British|home|domestic)|(?:tuition fees|fees) at the UK rate',text)
    restrictions = evidence(r'mobility rule|MSCA mobility|home fees|UK home students|domestic students|international applicants|nationality|citizenship|security clearance|restricted area|doctoral programme admission',text)
    rolling = evidence(r'(?:open|applications? (?:accepted|considered)|position remains open) until (?:filled|a suitable candidate)|rolling (?:basis|applications|deadline)|until a suitable candidate (?:is found|has been found)',text)
    explicit = bool(re.search(r'\bfully funded\b',text,re.I))
    employed = bool(re.search(r'100\s*%\s*employment|full.time (?:employment|position|contract)|employment contract|fixed.term contract|(?:100\s*%|full.time).{0,40}fixed.term',text,re.I))
    pay = bool(re.search(r'salary|gross per month|baseSalary|remuneration|stipend',text,re.I))
    duration = bool(re.search(r'\bduration\s*[:–-]?\s*(?:36|42|48)\s*months\b|(?:position|contract|employment|funding|studentship|offer|appointment).{0,110}\b(?:four|three|4|3)[ -]years?\b|\b(?:four|three|4|3)[ -]years?\b.{0,80}(?:position|contract|employment|funding|studentship|appointment)|(?:position|contract|employment|funding|studentship).{0,90}\b(?:36|42|48) months\b|one year.{0,100}another three years',text,re.I))
    fee_and_stipend = bool(re.search(r'(?:tuition|course) fees? (?:are |will be )?(?:fully )?(?:covered|waived)|(?:full|100%) tuition (?:fee )?(?:waiver|scholarship)|tuition fee scholarship|fee offset',text,re.I) and re.search(r'\b(?:living allowance|living stipend|annual stipend|monthly stipend|research living allowance)\b',text,re.I))
    competitive = evidence(r'funding (?:is )?(?:competitive|not guaranteed)|(?:eligible|may apply|can apply|invited to apply) for (?:a |the )?(?:doctoral |university |research )?scholarship|subject to (?:scholarship|funding) approval|partial scholarship|self.funded|stipend only|domestic applicants only',text)
    negative += competitive
    salaried = employed and duration and pay
    employment = employed and duration
    status = 'conflicting or conditional funding' if negative else 'explicit fully funded wording' if explicit else 'tuition and living stipend explicitly covered' if fee_and_stipend and duration else 'salaried doctoral contract with duration' if salaried else 'full-time multi-year employment; salary unspecified' if employment else 'unknown; manual verification'
    old = re.search(r'/uploads/(\d{4})/',url)
    historical = bool(old and int(old[1]) < datetime.datetime.now(datetime.timezone.utc).year-1)
    score = sum(v['points'] for v in scores.values())
    if collective_title(heading): score=min(score,59)
    bucket = 'archive review' if historical else 'priority review' if score >= 60 and (explicit or salaried) and not negative and candidate[0] != 'unknown' and ';' not in candidate[0] else 'uncertain review' if score >= 60 else 'lower score review'
    return {'title':heading,'deadline':candidate[0],'deadline_evidence':deadline_details(body)[1],'funding_evidence':funding,'funding_status':status,'funding_caveats':negative,'duration_evidence':evidence(r'\b(?:four|three|4|3)[ -]years?\b|\b\d+ months\b',text),'eligibility':'restrictions require confirmation' if restrictions else 'not verified','eligibility_restrictions':restrictions,'rolling_deadline_evidence':rolling,'eligibility_evidence':evidence(r'master.s degree|\bMSc\b|eligible|English proficiency|nationality|residency',text),'historical_url_flag':historical,'compatibility_score':score,'categories':scores,'possible_skill_gaps':gaps,'application_document_mentions':docs,'document_status':'mentions in application section' if doc_section else 'mentions only; requirements uncertain','application_constraints':evidence(r'maximum|at most|single PDF|one A4|page limit|mandatory|optional|combined into',text),'review_bucket':bucket,'status':'heuristic assessment; all leads require verification'}

# V10: conservative recruitment triage; deferred URLs remain in inventory.
@lru_cache(maxsize=180000)
def url_class(url, title='', snippet=''):
    title, snippet = title or '', snippet or ''
    path = urlsplit(url).path.lower()
    text = title + ' ' + path
    if snippet=='feed discovery' or title=='Public vacancy feed':return 'portal'
    if snippet in ('linked project candidate','aggregator source link') and not NEGROLE.search(text):return 'vacancy'
    if directory_candidate(url,title):return 'department_directory'
    if snippet == 'seed': return 'department_or_group' if dept_fields(url,title) and DEPT_STRUCTURE.search(text) else 'homepage'
    if NOISE.search(text) and not JOBTITLE.search(title): return 'deferred'
    if re.search(r'\bpost[ -]?doc(?:toral)?\b|\bprofessor\b', title, re.I) and not JOBTITLE.search(title.replace('Post-doctoral','Postdoc')): return 'deferred'
    if dept_fields(url,title) and DEPT_STRUCTURE.search(text) and not JOBTITLE.search(title) and not re.search(r'/job/view/|/vacancies/[^/]+-\d+',path): return 'department_or_group'
    if re.search(r'career.design.lab|career.guidance|training.program|trainingprogramme|student.profile|student.services|mailman|pipermail|mailing.list|student.organizations|wellbeing|well-being|mentoring', text, re.I) and not ROLE.search(title): return 'deferred'
    if re.search(r'/(?:19\d{2}|20[01]\d|202[0-3])/(?:0?[1-9]|1[0-2])(?:/|$)',path) and not ROLE.search(title): return 'archive'
    if re.search(r'\bpostdoc(?:toral)?\b|associate professor|senior researcher', title, re.I) and not ROLE.search(title): return 'deferred'
    if re.search(r'/uploads/(20\d{2})/', path) and path.endswith('.pdf'):
        year = int(re.search(r'/uploads/(20\d{2})/', path)[1])
        if year < datetime.datetime.now(datetime.timezone.utc).year - 1: return 'archive'
    if re.search(r'/news/|/newsroom/|/events/|/people/|training.program|doctoral.student.courses|course.book',text,re.I): return 'deferred'
    if ROLE.search(title) or re.search(r'phd[-_](?:position|student|candidate|vacanc)|doctoral[-_](?:position|candidate)|/job/view/|/vacancies/[^/]+', path): return 'vacancy'
    if re.search(r'course.book|candidacy.exam|annual.report|training.offer|for.phd.students|/news/|/newsroom/|/people/|/portalfiles/|/thesis', text, re.I): return 'deferred'
    if re.search(r'vacanc|career|/jobs|recruit|stellen|emploi|open.position|job.offer|phd.opportunit|phd.scholarship|doctoral.scholarship|funded.research.project|phd.project|research.project', text, re.I): return 'portal'
    if re.search(r'research.group|department|/research/|/schools/|/faculty/|/phd/|doctoral', text, re.I): return 'department_or_group'
    return 'deferred'


def planned_queue(rows, phase, seen, cap=80):
    groups = defaultdict(list)
    order = {'homepage':0,'portal':1,'vacancy':2,'department_or_group':3} if phase == 1 else {'vacancy':0,'portal':1,'department_or_group':2,'homepage':3}
    for n,u,t,sn in rows:
        kind = url_class(u,t,sn)
        if kind not in order or (n,u) in seen: continue
        scientific = bool(re.search(r'chemistry|physics|materials|nanoscience|molecular|chemical.engineering|biotech|biology|simulation', ' '.join((u,t or '',sn or '')),re.I))
        groups[n].append((order[kind],0 if scientific else 1,u))
    queues = {n:deque(sorted(items)[:cap]) for n,items in sorted(groups.items())}
    while queues:
        for n in list(queues):
            yield n,queues[n].popleft()[2]
            if not queues[n]: del queues[n]


# V12: inventory-derived listing seeds; current availability must be checked live.
PORTAL_ROOTS = {'https://www.uantwerpen.be/en/jobs/vacancies/': 'University of Antwerp', 'https://www.chalmers.se/en/about-chalmers/work-with-us/vacancies/': 'Chalmers University of Technology', 'https://werkenbij.uva.nl/en/vacancies': 'University of Amsterdam', 'https://emploi.cnrs.fr/Offres/Recherche.aspx?lang=EN': 'CNRS', 'https://www.dtu.dk/english/about/job-and-career/vacant-positions': 'Technical University of Denmark', 'https://www.helsinki.fi/en/about-us/careers/open-positions': 'University of Helsinki', 'https://www.aalto.fi/en/open-positions': 'Aalto University', 'https://jobs.ethz.ch/': 'ETH Zurich', 'https://careers.epfl.ch/go/PhD-Student/505174/': 'EPFL', 'https://careers.tudelft.nl/go/All-jobs/9021002/': 'Delft University of Technology'}

def doctoral_heading(text):
    return bool(re.search(r'\b(?:ph\.?d\.?|doctoral|doctorat|doktorand|promovendus|doktorandienst|predoctoral|doctorando|dottorato|doctorant)\b', text, re.I) and not re.search(r'\bpost[ -]?doc(?:toral)?\b',text,re.I))

def listing_link_kind(url,label):
    p=urlsplit(url); q=dict(parse_qsl(p.query)); path=p.path.lower()
    if re.search(r'/apply/?$|/favorites/?$',path) or any(k.lower().startswith('sort') for k in q): return None
    if re.search(r'/job/(?:view/|[^/]+/\d+)|/vacancies/[^/]+-\d+|/offres/doctorant/|/offres/emploi/',path) or 'rmjob' in q:
        return 'advertisement' if doctoral_heading(label+' '+path.replace('-',' ')) or not label.strip() else 'other_job'
    if doctoral_heading(label) and not re.search(r'^(phd|doctoral) (?:students?|education|programme|program)$',label.strip(),re.I): return 'advertisement'
    if any(k.lower() in ('page','p','o','startrow','offset','n','pagenumber') for k in q) or re.search(r'^(next(?: page)?|show more vacancies|load more|\d+|[›»])$',label.strip(),re.I): return 'pagination'
    if re.search(r'vacancies|open positions|job offers|academic vacancies|vacant positions',label,re.I): return 'listing'
    return None



# V13: conservative identity gate; uncertain records remain auditable.
NONJOB=re.compile(r'training progra[mme]+ for|training program|training programme|doctoral student profile|get to know us|meet our doctoral|student profile|credit plan|career planning|course offerings|doctoral student courses|doctoral courses|phd courses|credit transfer|programme committee|for new doctoral students|info session|mentoring for|model schedule|interview strategies|^doctoral students$|^phd students$|^doctoral education$|^open positions$|^vacancies$|^all jobs$|departmental phd projects|phd projects and funding|^phd programmes?$|^doctoral programmes?$',re.I)
JOBTITLE=re.compile(r'\b(?:ph\.?d\.?|doctoral|doctorat|doktorand\w*|promovendus)\s+(?:positions?|researchers?|candidates?|fellows?|studentships?|students?|projects?|scholarship holders?)\b|\b(?:positions?|vacancies|studentships?)\b.{0,45}\b(?:phd|doctoral)\b|\b(?:phd|doctoral)\b.{0,12}\b(?:in|on|for)\b|\b(?:doktorand\w*|promovendus|doctorant\w*)\b|\bcontrato predoctoral\b|\bdoctoral contract\b',re.I)
HIRING=re.compile(r'we (?:are (?:looking|seeking|hiring|recruiting)|invite applications|offer)|apply (?:now|online|by|before|for|no later)|application deadline|closing date|employment contract|gross monthly salary|submit (?:your|an) application|solliciteer|bewerbung|documents? (?:to|for) your application',re.I)
def vacancy_key(url):
    p=urlsplit(url); host=(p.hostname or '').lower().removeprefix('www.')
    path=p.path.removesuffix('/apply').rstrip('/')
    q=sorted((k.lower(),v) for k,v in parse_qsl(p.query) if not k.lower().startswith('utm_') and k.lower() not in ('fbclid','gclid','lang','language'))
    return host+path+('?' + urlencode(q) if q else '')
def validate_identity(body,title,url):
    heading=body.split('\n',1)[0].removeprefix('TITLE: ').strip() if body.startswith('TITLE: ') else title.strip()
    if not heading and body: heading=' '.join(body.split())[:180]
    path=urlsplit(url).path.lower()
    if CLOSED.search(body): return 'archive','explicit closure'
    d=strict_deadline(body)
    if d!='unknown' and all(x<str(datetime.datetime.now(datetime.timezone.utc).date()) for x in d.split('; ')): return 'archive','deadline elapsed'
    if re.search(r'/pipermail/|/archive/|/archives/',path) or (path.endswith('.pdf') and re.search(r'(?:19\d{2}|200\d|201\d)[-_./]?|trainingprogram',path) and not re.search(r'20[2-9]\d',path)): return 'archive','archive URL'
    if NONJOB.search(heading) or re.search(r'/doctoral-education/|/new-students/|/events/|/people/',path): return 'rejected','student information or listing (follow project links)'
    if re.search(r'/news/|/newsroom/',path) and not (JOBTITLE.search(heading) and d!='unknown' and HIRING.search(body) and FUND.search(body) and not collective_title(heading)):
        return 'rejected','general news; no individual dated funded vacancy'
    if re.search(r'\bpost[ -]?doc(?:toral)?\b|\bprofessor\b',heading,re.I): return 'rejected','postdoctoral, faculty or mixed heading'
    if path.rstrip('/').endswith('/apply'): return 'duplicate','application form URL'
    if collective_title(heading) or re.match(r'^(?:possible|potential|example|sample) (?:MPhil/)?(?:PhD|doctoral) projects',heading,re.I): return 'uncertain','collective listing; follow individual project links'
    if not JOBTITLE.search(heading):
        local_role=bool(re.search(r'博士.{0,16}(?:招生|招聘|募集|公募|研究生|研究课题|研究課題|课题|課題)|(?:募集|招聘|招收|公募).{0,16}博士',heading))
        if local_role and FUND.search(body) and (d!='unknown' or RECRUIT.search(body)):
            return 'accepted','local-language individual doctoral lead; funding and eligibility require verification'
        # A project catalogue's detail page may have a scientific title rather than 'PhD'.
        # Only known official project-detail paths plus explicit project-level evidence qualify.
        if not (regional_project_path(url) and PHD.search(body) and FUND.search(body) and HIRING.search(body) and not re.search(r'\bmultiple (?:PhD|doctoral) (?:projects|opportunities|positions)|(?:following|available) projects (?:are|include)',body,re.I)):
            return 'uncertain','no explicit individual doctoral job heading'
    if not (HIRING.search(body) or d!='unknown'): return 'uncertain','no hiring evidence'
    return 'accepted','doctoral job heading and hiring wording'
EXPANSION = [('University of Oxford', 'ox.ac.uk', 'https://www.jobs.ox.ac.uk/'), ('University of Cambridge', 'cam.ac.uk', 'https://www.jobs.cam.ac.uk/'), ('Imperial College London', 'imperial.ac.uk', 'https://www.imperial.ac.uk/jobs/'), ('University College London', 'ucl.ac.uk', 'https://www.ucl.ac.uk/work-at-ucl/'), ('Technical University of Munich', 'tum.de', 'https://www.tum.de/en/about-tum/careers-and-jobs'), ('LMU Munich', 'lmu.de', 'https://www.lmu.de/en/about-lmu/working-at-lmu/'), ('Heidelberg University', 'uni-heidelberg.de', 'https://www.uni-heidelberg.de/en/job-market'), ('RWTH Aachen University', 'rwth-aachen.de', 'https://www.rwth-aachen.de/'), ('Karlsruhe Institute of Technology', 'kit.edu', 'https://www.pse.kit.edu/english/karriere.php'), ('University of Groningen', 'rug.nl', 'https://www.rug.nl/about-ug/work-with-us/job-opportunities/'), ('Eindhoven University of Technology', 'tue.nl', 'https://jobs.tue.nl/en/'), ('University of Twente', 'utwente.nl', 'https://www.utwente.nl/en/organisation/careers/'), ('Utrecht University', 'uu.nl', 'https://www.uu.nl/en/organisation/working-at-utrecht-university/jobs'), ('KU Leuven', 'kuleuven.be', 'https://www.kuleuven.be/personeel/jobsite/jobs'), ('Ghent University', 'ugent.be', 'https://jobs.ugent.be/'), ('Lund University', 'lu.se', 'https://www.lunduniversity.lu.se/about-university/work-lund-university'), ('KTH Royal Institute of Technology', 'kth.se', 'https://www.kth.se/en/om/work-at-kth/lediga-jobb'), ('Uppsala University', 'uu.se', 'https://www.uu.se/en/about-uu/join-us/jobs-and-vacancies'), ('University of Copenhagen', 'ku.dk', 'https://employment.ku.dk/phd/'), ('Aarhus University', 'au.dk', 'https://international.au.dk/about/profile/vacant-positions')]
EXPANSION += [('University of Manchester', 'manchester.ac.uk', 'https://www.jobs.manchester.ac.uk/'), ('University of Bristol', 'bristol.ac.uk', 'https://www.bristol.ac.uk/jobs/'), ('University of Warwick', 'warwick.ac.uk', 'https://warwick.ac.uk/services/humanresources/vacancies/'), ('University of Birmingham', 'birmingham.ac.uk', 'https://www.birmingham.ac.uk/jobs'), ('University of Leeds', 'leeds.ac.uk', 'https://jobs.leeds.ac.uk/'), ('University of Sheffield', 'sheffield.ac.uk', 'https://www.sheffield.ac.uk/jobs'), ('University of Southampton', 'soton.ac.uk', 'https://jobs.soton.ac.uk/'), ('University of Nottingham', 'nottingham.ac.uk', 'https://jobs.nottingham.ac.uk/'), ('University of Bath', 'bath.ac.uk', 'https://www.bath.ac.uk/jobs/'), ('University of York', 'york.ac.uk', 'https://jobs.york.ac.uk/'), ('University of Bonn', 'uni-bonn.de', 'https://www.uni-bonn.de/en/university/working-at-the-university'), ('TU Dresden', 'tu-dresden.de', 'https://tu-dresden.de/tu-dresden/arbeiten-an-der-tud/stellenangebote'), ('Technical University of Berlin', 'tu.berlin', 'https://www.tu.berlin/en/working-at-tu-berlin'), ('University of Hamburg', 'uni-hamburg.de', 'https://www.uni-hamburg.de/en/stellenangebote.html'), ('University of Göttingen', 'uni-goettingen.de', 'https://www.uni-goettingen.de/en/'), ('University of Basel', 'unibas.ch', 'https://jobs.unibas.ch/'), ('University of Zurich', 'uzh.ch', 'https://www.uzh.ch/en/explore/work.html'), ('University of Geneva', 'unige.ch', 'https://www.unige.ch/'), ('University of Vienna', 'univie.ac.at', 'https://jobs.univie.ac.at/'), ('TU Wien', 'tuwien.at', 'https://jobs.tuwien.ac.at/'), ('University of Oslo', 'uio.no', 'https://www.uio.no/english/about/vacancies/'), ('Norwegian University of Science and Technology', 'ntnu.edu', 'https://www.ntnu.edu/vacancies'), ('University of Bergen', 'uib.no', 'https://www.uib.no/en/about/84777/vacant-positions'), ('Stockholm University', 'su.se', 'https://www.su.se/english/about-the-university/work-at-su'), ('Linköping University', 'liu.se', 'https://liu.se/en/work-at-liu/vacancies'), ('AMOLF', 'amolf.nl', 'https://amolf.nl/jobs'), ('Forschungszentrum Jülich', 'fz-juelich.de', 'https://www.fz-juelich.de/en/careers'), ('Empa', 'empa.ch', 'https://www.empa.ch/web/empa/jobs'), ('Institute of Science and Technology Austria (ISTA)', 'ista.ac.at', 'https://ista.ac.at/en/jobs/'), ('Max Planck Institute for Polymer Research', 'mpip-mainz.mpg.de', 'https://www.mpip-mainz.mpg.de/')]
PORTAL_ROOTS.update({p:n for n,d,p in EXPANSION})

EXTERNAL = {"Institute of Chemical Research of Catalonia (ICIQ)": {"terra-med.euroregio.eu"}, "University of Twente": {"utwentecareers.nl"}, "University of Oslo": {"jobbnorge.no"}, "Norwegian University of Science and Technology": {"jobbnorge.no"}, "University of Bergen": {"jobbnorge.no"}}

@lru_cache(maxsize=12288)
def allowed_host(name, host, original):
    if not host or not original: return False
    domains = {original.removeprefix("www.")} | EXTERNAL.get(name,set())
    if name in REGISTRY: domains.add(REGISTRY[name].removeprefix("www."))
    domains |= {d for n,d,p in EXPANSION if n==name}
    domains |= {urlsplit(p).hostname.removeprefix("www.") for p,n in PORTAL_ROOTS.items() if n==name}
    return any(host==d or host.endswith("."+d) for d in domains)


# Original user roster: 126 universities + 62 research centres.
# Domains are seed hints, not proof of working or exhaustive recruitment endpoints.
REGISTRY_TEXT = """Imperial College London|imperial.ac.uk
University of Oxford|ox.ac.uk
University of Cambridge|cam.ac.uk
University College London|ucl.ac.uk
ETH Zurich|ethz.ch
EPFL|epfl.ch
Technical University of Munich|tum.de
Université Paris Sciences et Lettres|psl.eu
King's College London|kcl.ac.uk
University of Manchester|manchester.ac.uk
Institut Polytechnique de Paris|ip-paris.fr
Delft University of Technology|tudelft.nl
University of Bristol|bristol.ac.uk
KU Leuven|kuleuven.be
University of Amsterdam|uva.nl
LMU Munich|lmu.de
London School of Economics|lse.ac.uk
University of Warwick|warwick.ac.uk
University of Birmingham|birmingham.ac.uk
Lund University|lu.se
Sorbonne University|sorbonne-universite.fr
Université Paris-Saclay|universite-paris-saclay.fr
University of Leeds|leeds.ac.uk
University of Sheffield|sheffield.ac.uk
KTH Royal Institute of Technology|kth.se
Durham University|durham.ac.uk
Heidelberg University|uni-heidelberg.de
Uppsala University|uu.se
Politecnico di Milano|polimi.it
University of Copenhagen|ku.dk
University of Nottingham|nottingham.ac.uk
Free University of Berlin|fu-berlin.de
University of Zurich|uzh.ch
Queen Mary University of London|qmul.ac.uk
RWTH Aachen University|rwth-aachen.de
Technical University of Denmark|dtu.dk
Karlsruhe Institute of Technology|kit.edu
University of Southampton|soton.ac.uk
Sapienza University of Rome|uniroma1.it
Utrecht University|uu.nl
Leiden University|universiteitleiden.nl
University of Bologna|unibo.it
University of Helsinki|helsinki.fi
University of Bath|bath.ac.uk
Aalto University|aalto.fi
Aarhus University|au.dk
University of Oslo|uio.no
University of Exeter|exeter.ac.uk
University of Liverpool|liverpool.ac.uk
Humboldt University of Berlin|hu-berlin.de
University of Vienna|univie.ac.at
Erasmus University Rotterdam|eur.nl
Newcastle University|ncl.ac.uk
University of Basel|unibas.ch
Ghent University|ugent.be
Eindhoven University of Technology|tue.nl
Wageningen University & Research|wur.nl
University of Groningen|rug.nl
Technical University of Berlin|tu.berlin
University of York|york.ac.uk
Lancaster University|lancaster.ac.uk
University of Barcelona|ub.edu
Stockholm University|su.se
University of Geneva|unige.ch
Chalmers University of Technology|chalmers.se
TU Dresden|tu-dresden.de
Vrije Universiteit Amsterdam|vu.nl
TU Wien|tuwien.at
University of Reading|reading.ac.uk
UCLouvain|uclouvain.be
Complutense University of Madrid|ucm.es
Loughborough University|lboro.ac.uk
University of Padua|unipd.it
Politecnico di Torino|polito.it
University of Bonn|uni-bonn.de
University of Hamburg|uni-hamburg.de
Autonomous University of Barcelona|uab.cat
University of Twente|utwente.nl
Autonomous University of Madrid|uam.es
ENS Lyon|ens-lyon.fr
Central European University|ceu.edu
University of Surrey|surrey.ac.uk
Université Paris 1 Panthéon-Sorbonne|pantheonsorbonne.fr
Université libre de Bruxelles|ulb.be
Pompeu Fabra University|upf.edu
Norwegian University of Science and Technology|ntnu.edu
University of Milan|unimi.it
University of Sussex|sussex.ac.uk
University of Antwerp|uantwerpen.be
Radboud University|ru.nl
University of Bergen|uib.no
University of Southern Denmark|sdu.dk
Université Paris Cité|u-paris.fr
University of Leicester|le.ac.uk
Aalborg University|aau.dk
University of Innsbruck|uibk.ac.at
Brunel University London|brunel.ac.uk
Birkbeck, University of London|bbk.ac.uk
Sciences Po|sciencespo.fr
University of Oulu|oulu.fi
City St George's, University of London|city.ac.uk
National Technical University of Athens|ntua.gr
Université Grenoble Alpes|univ-grenoble-alpes.fr
LUT University|lut.fi
University of Turku|utu.fi
University of Strasbourg|unistra.fr
University of Montpellier|umontpellier.fr
University of Göttingen|uni-goettingen.de
University of Gothenburg|gu.se
Linköping University|liu.se
Umeå University|umu.se
University of Bern|unibe.ch
University of Lausanne|unil.ch
BOKU University|boku.ac.at
Johannes Kepler University Linz|jku.at
Medical University of Vienna|meduniwien.ac.at
Vrije Universiteit Brussel|vub.be
University of Liège|uliege.be
University of Pisa|unipi.it
Scuola Normale Superiore|sns.it
University of Trento|unitn.it
University of Naples Federico II|unina.it
University of Jyväskylä|jyu.fi
Åbo Akademi University|abo.fi
University of Crete|uoc.gr
University of Patras|upatras.gr
CNRS|cnrs.fr
CEA|cea.fr
INSERM|inserm.fr
Institut Pasteur|pasteur.fr
INRIA|inria.fr
Max Planck Institute for Multidisciplinary Sciences|mpinat.mpg.de
Max Planck Institute of Biophysics|biophys.mpg.de
Max Planck Institute for Polymer Research|mpip-mainz.mpg.de
Max Planck Institute for Solid State Research|fkf.mpg.de
Max Planck Institute for Chemical Physics of Solids|cpfs.mpg.de
Forschungszentrum Jülich|fz-juelich.de
Heidelberg Institute for Theoretical Studies (HITS)|h-its.org
Helmholtz-Zentrum Berlin (HZB)|helmholtz-berlin.de
AMOLF|amolf.nl
Dutch Institute for Fundamental Energy Research (DIFFER)|differ.nl
Centrum Wiskunde & Informatica (CWI)|cwi.nl
Netherlands Cancer Institute (NKI)|nki.nl
Utrecht Institute for Pharmaceutical Sciences (UIPS)|uu.nl
Hylleraas Centre for Quantum Molecular Sciences|uio.no
Centre for Quantum Spintronics (QuSpin)|ntnu.edu
SINTEF|sintef.no
NORCE Norwegian Research Centre|norceresearch.no
University of Copenhagen — Department of Chemistry|chem.ku.dk
Interdisciplinary Nanoscience Center (iNANO)|inano.au.dk
DTU Chemistry|kemi.dtu.dk
DTU Energy|energy.dtu.dk
MEMPHYS — Center for Biomembrane Physics|sdu.dk
Novo Nordisk Foundation Center for Protein Research|cpr.ku.dk
Karolinska Institutet (KI)|ki.se
Science for Life Laboratory (SciLifeLab)|scilifelab.se
Paul Scherrer Institute (PSI)|psi.ch
Swiss National Supercomputing Centre (CSCS)|cscs.ch
Empa|empa.ch
Swiss Institute of Bioinformatics (SIB)|sib.swiss
NCCR MARVEL|nccr-marvel.ch
Institute of Science and Technology Austria (ISTA)|ista.ac.at
Research Institute of Molecular Pathology (IMP)|imp.ac.at
Institute of Molecular Biotechnology (IMBA)|imba.oeaw.ac.at
VIB — Flanders Institute for Biotechnology|vib.be
Center for Molecular Modeling (CMM)|molmod.ugent.be
imec|imec-int.com
Belgian Nuclear Research Centre (SCK CEN)|sckcen.be
Institute for Research in Biomedicine (IRB Barcelona)|irbbarcelona.org
Barcelona Supercomputing Center (BSC)|bsc.es
Institute of Chemical Research of Catalonia (ICIQ)|iciq.org
Centre for Genomic Regulation (CRG)|crg.eu
Spanish National Research Council (CSIC)|csic.es
CIC bioGUNE|cicbiogune.es
Donostia International Physics Center (DIPC)|dipc.ehu.eus
Institute of Theoretical and Computational Chemistry (IQTCUB)|ub.edu
International School for Advanced Studies (SISSA)|sissa.it
Italian Institute of Technology (IIT)|iit.it
National Research Council (CNR)|cnr.it
International Centre for Theoretical Physics (ICTP)|ictp.it
CSC – IT Center for Science|csc.fi
Helsinki Institute of Life Science (HiLIFE)|helsinki.fi
Institute of Biotechnology, University of Helsinki|helsinki.fi
VTT Technical Research Centre of Finland|vttresearch.com
BioCity Turku|biocityturku.fi
Foundation for Research and Technology – Hellas (FORTH)|forth.gr
National Hellenic Research Foundation (NHRF)|eie.gr
National Centre for Scientific Research Demokritos|demokritos.gr
"""
REGISTRY = dict(line.split('|',1) for line in REGISTRY_TEXT.strip().splitlines())
EXTRA_ROOTS = {
'London School of Economics':'https://jobs.lse.ac.uk/',
'University of Leiden':'https://www.universiteitleiden.nl/en/vacancies',
'University of Exeter':'https://jobs.exeter.ac.uk/',
'University of Liverpool':'https://www.liverpool.ac.uk/working/jobvacancies/',
'Newcastle University':'https://jobs.ncl.ac.uk/',
'University of Helsinki':'https://www.helsinki.fi/en/about-us/careers/open-positions',
'University of Jyväskylä':'https://www.jyu.fi/en/work-with-us',
'Karolinska Institutet (KI)':'https://ki.se/en/about-ki/jobs-at-ki',
'VIB — Flanders Institute for Biotechnology':'https://jobs.vib.be/',
'Paul Scherrer Institute (PSI)':'https://www.psi.ch/en/hr/job-opportunities',
'Institute of Chemical Research of Catalonia (ICIQ)':'https://www.iciq.org/jobs/',
'University of Southern Denmark':'https://www.sdu.dk/en/service/ledige_stillinger',
'University of Oulu':'https://www.oulu.fi/en/university/careers',
'University of Gothenburg':'https://www.gu.se/en/work-at-the-university',
'Umeå University':'https://www.umu.se/en/work-with-us/',
'University of Bern':'https://www.unibe.ch/',
'University of Copenhagen — Department of Chemistry':'https://chem.ku.dk/',
'DTU Chemistry':'https://www.kemi.dtu.dk/english',
'DTU Energy':'https://www.energy.dtu.dk/english',
}
EXTRA_ROOTS['Leiden University']=EXTRA_ROOTS.pop('University of Leiden')
PORTAL_ROOTS.update({u:n for n,u in EXTRA_ROOTS.items()})
ALIASES={'National Centre for Scientific Research (CNRS)':'CNRS','Swiss Federal Laboratories for Materials Science and Technology (Empa)':'Empa','TU Delft':'Delft University of Technology','UCL':'University College London','DTU':'Technical University of Denmark'}
DEPT_PATTERNS={
    'chemistry':r'\bchemistry\b|\bchimie\b|\bchemie\b',
    'physics':r'\bphysics\b|\bphysik\b|\bphysique\b',
    'chemical engineering':r'chemical.engineering|chemical.process|génie.chimique|verfahrenstechnik',
    'materials science and engineering':r'materials.science|materials.engineering|materialwissenschaft|werkstoff',
    'biology':r'\bbiology\b|\bbiologie\b|life.sciences',
    'biotech engineering':r'biotechnolog|bioengineering|biological.engineering'}

# All 188 names are scheduled by default; every item remains subject to access,
# robots, configured limits, and the five-hour runner budget.
# Linked evidence is never imported from an arbitrary off-site posting.
# Only project-specific documents on the institution domain or an explicit
# programme-partner allowlist are consumed; general guides remain audit leads.
def support_kind(url,label=''):
    p=urlsplit(url); path=p.path.lower()
    text=label+' '+path
    if re.search(r'guide.for.applicants|application.guide|how.to.apply|application.documents|candidate.guide',text,re.I):
        return 'application_guide'
    if path.endswith('.pdf') and re.search(r'phd|doctoral|doctorat|thesis|project|full.offer|job.description|vacanc|studentship|offer.template|offertemplate',text,re.I):
        return 'project_document'
    return None

def project_heading(body):
    # PDF layout text often includes the title beneath this field.
    m=re.search(r'(?:title of the thesis project|title of the phd project|project title|thesis title)\s*[:–-]?\s*(.+?)(?=\n\s*(?:host institution|co.supervision|country|host research unit|supervisor|project description|research area)|\Z)',body,re.I|re.S)
    if not m: return ''
    title=' '.join(m.group(1).split())
    return title[:180] if 5<=len(title)<=250 else ''

def project_body(pdf,parent):
    title=project_heading(pdf)
    if not title:return None
    # Inherit only current programme deadline and shared application section.
    # Do NOT inherit parent research topics, scoring or funding.
    deadline,ev=deadline_details(parent)
    section=re.search(r'(?:how to apply|application procedure|following required documents|application documents)\s*[:–-]?',parent,re.I)
    shared=parent[section.start():section.start()+3500] if section else ''
    # Make the actual project title the first line; drop programme introduction.
    marker=re.search(r'title of the thesis project|title of the phd project|project title|thesis title',pdf,re.I)
    local=pdf[marker.start():] if marker else pdf
    return 'TITLE: PhD project: '+title+'\n'+local+'\nShared programme application requirements:\n'+shared+('\nApplication deadline: '+deadline if deadline!='unknown' and ';' not in deadline else '')

# Hints for institutional portals with no successful V16 retrieval. The URLs
# are seeds to test, not verified or exhaustive career listings.
PORTAL_HINTS={
    "King's College London":"https://www.kcl.ac.uk/jobs",
    "University of Bristol":"https://www.bristol.ac.uk/jobs/",
    "Durham University":"https://www.durham.ac.uk/jobs/",
    "University of Zurich":"https://jobs.uzh.ch/",
    "University of Geneva":"https://jobs.unige.ch/",
    "University of Barcelona":"https://web.ub.edu/",
    "UCLouvain":"https://uclouvain.be/",
    "ENS Lyon":"https://www.ens-lyon.fr/",
    "University of Leicester":"https://jobs.le.ac.uk/",
    "Sciences Po":"https://www.sciencespo.fr/",
    "University of Liège":"https://www.uliege.be/",
    "University of Pisa":"https://www.unipi.it/",
    "Institut Pasteur":"https://www.pasteur.fr/",
    "Max Planck Institute for Chemical Physics of Solids":"https://www.cpfs.mpg.de/",
    "Empa":"https://www.empa.ch/web/empa/jobs",
    "Spanish National Research Council (CSIC)":"https://www.csic.es/",
    "International School for Advanced Studies (SISSA)":"https://www.sissa.it/",
    "Helsinki Institute of Life Science (HiLIFE)":"https://www.helsinki.fi/en/helsinki-institute-life-science",
    "Delft University of Technology":"https://careers.tudelft.nl/",
    "University of Groningen":"https://werkenbij.rug.nl/",
    "Institute of Chemical Research of Catalonia (ICIQ)":"https://careers.iciq.org/jobs",
}
PORTAL_ROOTS.update({u:n for n,u in PORTAL_HINTS.items() if n in REGISTRY})

# Official institutional and explicit partner pages identified in public web sources; live access and vacancy status still must be checked.
RECOVERY_ROOTS = {'Université Paris Sciences et Lettres': ['https://prism.psl.eu/-Projects-'], 'University of Bristol': ['https://www.bristol.ac.uk/chemistry/postgraduate/pg-vacancies/', 'https://www.bristol.ac.uk/chemistry/postgraduate/pg-vacancies/phd-studentships-chemistry/'], 'Durham University': ['https://www.durham.ac.uk/departments/academic/physics/postgraduate-study/studentships-funding/', 'https://www.durham.ac.uk/research/institutes-and-centres/condensed-matter-physics/phd-projects/phd-opportunities/'], 'University of Geneva': ['https://www.unige.ch/fitzpatricklab/index.php/positions'], 'ENS Lyon': ['https://www.ens-lyon.fr/en/about-us/working-ens-de-lyon/academic-and-research-positions/phd-postdoc-positions'], 'Institut Pasteur': ['https://research.pasteur.fr/en/project/pact_doctoral_network/'], 'Empa': ['https://www.empa.ch/jobsandeducation'], 'Institute of Molecular Biotechnology (IMBA)': ['https://www.oeaw.ac.at/imba/career-education/open-positions', 'https://training.vbc.ac.at/'], 'Spanish National Research Council (CSIC)': ['https://www.icmm.csic.es/en/joboffer/contrato-predoctoral-en-microscopia-de-fuerzas-guiada-por-inteligencia-artificial-para'], 'National Research Council (CNR)': ['https://selezionionline.cnr.it/jconon/home?lang=en'], 'University of Barcelona': ['https://web.ub.edu/en/web/beques-doctorat/fpi'], 'Institute for Research in Biomedicine (IRB Barcelona)': ['https://www.irbbarcelona.org/en/careers'], 'University of Naples Federico II': ['https://www.slam.unina.it/join-us/'], 'Johannes Kepler University Linz': ['https://www.jku.at/zentrum-fuer-oberflaechen-und-nanoanalytik-zona/cdl-n-phase/open-positions-and-theses/'], 'CIC bioGUNE': ['https://www.cicbiogune.es/node/25258'], 'Institute of Theoretical and Computational Chemistry (IQTCUB)': ['https://www.iqtc.ub.edu/'], 'University of Copenhagen — Department of Chemistry': ['https://employment.ku.dk/phd/'], 'University of Liège': ['https://www.giga.uliege.be/cms/c_4113263/en/giga']}
PORTAL_ROOTS.update({u:n for n,urls in RECOVERY_ROOTS.items() if n in REGISTRY for u in urls})

# V19: separate auditable source discovery, discipline reservations and
# recruitment-first queue. Seeds are hints, not proof of available jobs.
NOISE=re.compile(r'apprenticeship|internship case stud|career.guidance|career.advice|student.committee|for.staff|staff.benefit|/alumni(?:/|$)|/publications(?:/|$)|/publication-list|/people(?:/|$)|/news(?:/|$)|/events(?:/|$)|/courses(?:/|$)|/undergraduate(?:/|$)|/summer.school|/training(?:/|$)|/cookie|/privacy|/accessibility|/login|/saml|/logout',re.I)
DEPT_STRUCTURE=re.compile(r'department|faculty|faculties|school.of|/schools/|institute.of|research.group|/research/|/phd/|postgraduate.research|/chemistry(?:/|$)|/physics(?:/|$)|/biology(?:/|$)|/life-sciences(?:/|$)|/bioengineering(?:/|$)|/materials(?:/|$)|/chemical-engineering(?:/|$)|/biotechnology(?:/|$)',re.I)
RECRUIT=re.compile(r'phd[- /_]*(?:position|studentship|vacanc|opportunit|project|admission)|doctoral[- /_]*(?:position|vacanc|opportunit|project)|open[- /_]*positions|vacanc|recruit|stellenangebot|job.offer|offres.d.emploi|doctorant',re.I)
DEPT_PATTERNS.update({
    'chemistry':r'\bchemistry\b|\bchimie\b|\bchemie\b|\bquimica\b|\bquímica\b|\bchimica\b|\bkemi\b|\bkemia\b|chemisch|\bchem\b',
    'physics':r'\bphysics\b|\bphysik\b|\bphysique\b|\bfysik\b|\bfysikk\b|\bfysica\b|\bfisica\b|\bfísica\b|\bphys\b',
    'chemical engineering':r'chemical.engineering|chemical.process|g[eé]nie.chimique|verfahrenstechnik|chemieingenieur|ingegneria.chimica|ingenier[ií]a.qu[ií]mica|kemiteknik|chemische.technologie',
    'materials science and engineering':r'materials.science|materials.engineering|materialwissenschaft|werkstoff|scienza.dei.materiali|science.des.mat[eé]riaux|materialteknik|materials.department|\bmaterials\b',
    'biology':r'\bbiology\b|\bbiologie\b|life.sciences|\bbiologi\b|\bbiologia\b|\bbiología\b|biosciences',
    'biotech engineering':r'biotechnolog|biotechnik|bioengineering|biological.engineering|bioingenier|bioprocess|biomedic.*engineering'})
@lru_cache(maxsize=180000)
def dept_fields(url,title=''):
    p=urlsplit(url)
    text=' '.join((p.hostname or '',p.path,title or '')).replace('_',' ').replace('-',' ').replace('.',' ')
    return tuple(f for f,pat in DEPT_PATTERNS.items() if re.search(pat,text,re.I))

def collective_title(heading):
    return bool(re.search(r'^(?:phd studentships|phd projects|available phd projects(?: in .+)?|doctoral projects|phd opportunities|doctoral opportunities|phd vacancies|doctoral vacancies)(?:\s*[:–-].*)?$|\b[2-9]\d*\s+(?:phd|doctoral)\s+positions|predoctoral programme|list of (?:phd|doctoral) projects',heading.strip(),re.I))

def dept_rank(url,title,stamp='',status=''):
    # A shallow school/department homepage or its recruitment page beats an
    # arbitrary publication, profile or research article containing keywords.
    p=urlsplit(url)
    text=(title or '')+' '+p.path
    return (0 if RECRUIT.search(text) else 1,
            1 if p.query else 0,
            0 if DEPT_STRUCTURE.search(text) else 1,
            1 if status in ('blocked','redirect_external','error') else 0,
            len([x for x in p.path.split('/') if x]), stamp or '',url)

# Public official entry pages found in source research; search coverage is never assumed.
EUROPE_COUNT=len(REGISTRY)
REGIONAL_ROOTS={
 'Okinawa Institute of Science and Technology':('Japan','oist.jp',['https://www.oist.jp/admissions/phd-program/apply-phd','https://www.oist.jp/education/student-support']),
 'RIKEN':('Japan','riken.jp',['https://www.riken.jp/en/careers/programs/ipa/index.html']),
 'University of Chinese Academy of Sciences':('China','ucas.ac.cn',['https://english.ucas.ac.cn/index.php/admission/international-students/financial-aid/6827-ucas-scholarship-for-international-students-2027-call-for-application','https://english.ucas.ac.cn/index.php/admission/international-students/notice/6821-call-for-2027-master-s-doctoral-degree-programs-for-international-students','https://english.ucas.edu.cn/index.php/admission/international-students/financial-aid/6825-cas-anso-scholarship-2027-call-for-applications-to-study-at-ucas','https://english.ucas.ac.cn/index.php/admission/international-students/financial-aid']),
 'UNSW Sydney':('Australia','unsw.edu.au',['https://www.unsw.edu.au/research/hdr/find-a-project','https://www.unsw.edu.au/research/hdr/scholarships/main-funding-schemes']),
 'Monash University':('Australia','monash.edu',['https://www.monash.edu/science/schools/chemistry/current-students/graduate_research/scholarships']),
 'University of Queensland':('Australia','uq.edu.au',['https://study.uq.edu.au/study-options/phd-mphil-professional-doctorate/projects']),
 'University of Melbourne':('Australia','unimelb.edu.au',['https://science.unimelb.edu.au/study/graduate-research-in-science']),
 'RMIT University':('Australia','rmit.edu.au',['https://www.rmit.edu.au/scholarships/research/phd-scholarship-physics-photonics-optics']),
 'University of Auckland':('New Zealand','auckland.ac.nz',['https://www.auckland.ac.nz/en/abi/study-with-us/study-options/find-a-project/phd-projects.html','https://www.auckland.ac.nz/en/study/scholarships-and-awards/scholarship-types/postgraduate-scholarships/doctoral-scholarships/doctoral-research-and-travel-scholarships.html/1000.html']),
 'University of Otago':('New Zealand','otago.ac.nz',['https://www.otago.ac.nz/physics/postgraduate/postgraduate-degrees/phd','https://blogs.otago.ac.nz/physicsnews/home/phd-opportunities/']),
}
# V21 supplemental official sources. The original 188 remain the European cohort.
REGIONAL_ROOTS.update({
 "University of Tokyo":("Japan","u-tokyo.ac.jp",["https://www.s.u-tokyo.ac.jp/en/admission/scholarship.html","https://www.chembio.t.u-tokyo.ac.jp/e/admission/scholarship.html"]),
 "Kyoto University":("Japan","kyoto-u.ac.jp",["https://www.kuchem.kyoto-u.ac.jp/en/graduate.html"]),
 "University of Osaka":("Japan","osaka-u.ac.jp",["https://www.fbs.osaka-u.ac.jp/en/student/scholarship/","https://www.osaka-u.ac.jp/en/admissions/intl-students"]),
 "Tohoku University":("Japan","tohoku.ac.jp",["https://www.simulation.imr.tohoku.ac.jp/eng/admission.html"]),
 "Tsinghua University":("China","tsinghua.edu.cn",["https://yz.tsinghua.edu.cn/en/Financial_Aid/Financial_Aid_System.htm","https://www.sigs.tsinghua.edu.cn/en/2026/0917/c7519a293346/page.htm"]),
 "University of Science and Technology of China":("China","ustc.edu.cn",["https://en.ustc.edu.cn/info/1059/1130.htm","https://faculty.ustc.edu.cn/wangh/en/zdylm/1045353/list/index.htm"]),
 "Zhejiang University":("China","zju.edu.cn",["https://iczu.zju.edu.cn/admissionsen/2026/1110/c95571a3225407/page.psp"]),
 "Shanghai Jiao Tong University":("China","sjtu.edu.cn",["https://en.sjtu.edu.cn/study-sjtu/prospective/degree-programs/270","https://gc.sjtu.edu.cn/admission/graduate-admission/tuition-fees-and-scholarships/"]),
 "Australian National University":("Australia","anu.edu.au",["https://chemistry.anu.edu.au/research/research-projects","https://chemistry.anu.edu.au/hdr-students"]),
 "Adelaide University":("Australia","adelaide.edu.au",["https://adelaide.edu.au/research/research-degrees/research-projects/","https://adelaide.edu.au/research/research-degrees/research-scholarships/"]),
 "University of Technology Sydney":("Australia","uts.edu.au",["https://www.uts.edu.au/for-students/admissions-entry/scholarships/uts-science-research-scholarships","https://www.uts.edu.au/about/faculties/engineering-and-information-technology/research/research-scholarships"]),
 "University of Canterbury":("New Zealand","canterbury.ac.nz",["https://www.canterbury.ac.nz/study/getting-started/scholarships/doctoral-scholarships/current-projects-with-scholarship-funding","https://www.canterbury.ac.nz/study/academic-study/science/science-research/biomolecular-interaction-centre/bic-careers"]),
 "Victoria University of Wellington":("New Zealand","wgtn.ac.nz",["https://www.wgtn.ac.nz/scps/phd-opportunities","https://www.wgtn.ac.nz/scps/phd-opportunities/scholarships"]),
 "University of Waikato":("New Zealand","waikato.ac.nz",["https://www.waikato.ac.nz/study/scholarships/funded-research-projects/","https://www.waikato.ac.nz/research/find-a-phd-opportunity/"]),
 "Massey University":("New Zealand","massey.ac.nz",["https://ctcp.massey.ac.nz/~theochem/index.php?group=&menu=positions&page=joinus"]),
})

REGIONAL_NAMES=set(REGIONAL_ROOTS)
for org,(region,domain,urls) in REGIONAL_ROOTS.items():
    REGISTRY[org]=domain
    PORTAL_ROOTS.update({u:org for u in urls})
PORTAL_ROOTS.update({
 'https://lifesciencesphd.unige.ch/jobs':'University of Geneva',
 'https://www.chem.uzh.ch/en/admin/jobs.html':'University of Zurich',
 'https://www.physik.uzh.ch/en/department/jobs.html':'University of Zurich',
 'https://www.physik.uzh.ch/en/researcharea/tpp/doctoral-application.html':'University of Zurich',
 'https://www.iit.it/phd':'Italian Institute of Technology (IIT)',
 'https://www.iit.it/phd-iit':'Italian Institute of Technology (IIT)',
 'https://set.kuleuven.be/phd/applicants':'KU Leuven',
 'https://research.kuleuven.be/en/career/phd/starting-phd':'KU Leuven',
 'https://www.bristol.ac.uk/physics/research/theory/postgrad/':'University of Bristol',
 'https://www.bristol.ac.uk/physics/study-with-us/postgraduate/phd-programmes/':'University of Bristol',
 'https://web.ub.edu/en/web/beques-doctorat/altres-ajuts':'University of Barcelona',
 'https://www.helsinki.fi/en/hilife-helsinki-institute-life-science/about-us/careers':'Helsinki Institute of Life Science (HiLIFE)',
 'https://www.helsinki.fi/en/hilife-helsinki-institute-life-science/units/institute-biotechnology/training-and-career-opportunities':'Institute of Biotechnology, University of Helsinki',
})


SOURCE_SEEDS={
    'AcademicTransfer':['https://www.academictransfer.com/en/jobs/'],
    'PhDScanner':['https://www.phdscanner.com/phd-vacancies/standard/','https://www.phdscanner.com/phd-postings/'],
    'FindAPhD':['https://www.findaphd.com/phds/?Keywords=chemistry+phd','https://www.findaphd.com/phds/?Keywords=molecular+dynamics','https://www.findaphd.com/phds/?Keywords=materials+science'],
    'EURAXESS':['https://euraxess.ec.europa.eu/jobs/search'],
    'ScholarshipDB':['https://scholarshipdb.net/molecular-dynamics-phd-scholarships','https://scholarshipdb.net/computational-chemistry-phd-scholarships','https://scholarshipdb.net/materials-science-phd-scholarships']}

@lru_cache(maxsize=155000)
def regional_project_path(url):
    p=urlsplit(url); host=p.hostname or ''; path=p.path.rstrip('/')
    return bool((PROJECT_DETAIL.search(path) and any(host==d or host.endswith('.'+d) for _,d,_ in REGIONAL_ROOTS.values())) or (host.endswith('.unsw.edu.au') and re.search(r'/research/hdr/our-projects/[^/]+$',path))
        or (host=='study.uq.edu.au' and re.search(r'/projects/[^/]+$',path))
        or (host.endswith('.monash.edu') and re.search(r'/scholarships/[^/]+$',path))
        or (host.endswith('.rmit.edu.au') and re.search(r'/scholarships/research/[^/]+$',path)))

@lru_cache(maxsize=155000)
def source_link_kind(name,url,label):
    label=label or ''
    if board_detail(name,url):return 'advertisement'
    if label=='Public vacancy feed':return 'listing'
    if name=='DAAD' and ('phdgermany' in url.lower() or 'phdgermany' in label.lower()) and not re.search(r'info|login|register|impressum',urlsplit(url).path,re.I):
        return 'listing'
    if urlsplit(url).hostname in ATS and '/jobid:' in unquote(url).lower():return 'advertisement'
    p=urlsplit(url); path=p.path.rstrip('/')
    if name=='EURAXESS' and re.fullmatch(r'/jobs/\d+',path): return 'advertisement'
    if name=='AcademicTransfer' and re.search(r'/en/jobs/\d+(?:/[^/]+)?$',path): return 'advertisement'
    if name=='FindAPhD' and (re.search(r'/phds/project/[^/]+',path) or 'p' in dict(parse_qsl(p.query)) and '/phds/project' in path): return 'advertisement'
    if name=='ScholarshipDB' and re.search(r'/scholarships-in-[^/]+/[^/]+',path): return 'advertisement'
    if name=='PhDScanner' and re.search(r'/(?:phd-postings|phd-vacancies)/[^/]+/[^/]+$',path): return 'advertisement'
    if regional_project_path(url): return 'advertisement'
    if (p.hostname or '').endswith('kuleuven.be') and re.search(r'/personeel/jobsite/jobs/\d+$',path):return 'advertisement'
    if (p.hostname or '').endswith('uzh.ch') and re.search(r'/job-vacancies/[^/]+/[^/]+$',path):return 'advertisement'
    if (p.hostname or '').endswith('jku.at') and 'jobOfferId' in dict(parse_qsl(p.query)):return 'advertisement'
    return listing_link_kind(url,label)

def structured_job_title(soup):
    found=[]
    def walk(v,depth=0):
        if depth>10:return
        if isinstance(v,list):
            for x in v[:500]:walk(x,depth+1)
        elif isinstance(v,dict):
            kind=v.get('@type',[])
            if 'JobPosting' in ([kind] if isinstance(kind,str) else kind if isinstance(kind,list) else []) and isinstance(v.get('title'),str):
                found.append(v['title'])
            if '@graph' in v:walk(v['@graph'],depth+1)
    for tag in soup.select('script[type="application/ld+json"]'):
        try:walk(json.loads(tag.get_text()))
        except (ValueError,TypeError):pass
    return found[0][:500] if len(set(found))==1 else ''

def structured_links(soup,current):
    # Only public JSON-LD explicitly embedded in the retrieved page.
    def walk(v,depth=0):
        if depth>12:return
        if isinstance(v,list):
            for x in v[:500]: yield from walk(x,depth+1)
        elif isinstance(v,dict):
            kind=v.get('@type',[])
            kinds=[kind] if isinstance(kind,str) else kind if isinstance(kind,list) else []
            if 'JobPosting' in kinds or 'ListItem' in kinds:
                u=v.get('url') or (v.get('item') if isinstance(v.get('item'),str) else None)
                if isinstance(u,str):yield u,str(v.get('title') or v.get('name') or '')[:500]
            for k in ('@graph','itemListElement','item','mainEntity'):
                if k in v:yield from walk(v[k],depth+1)
    for tag in soup.select('script[type="application/ld+json"]'):
        try:yield from walk(json.loads(tag.get_text()))
        except (ValueError,TypeError):pass

# URLs discovered through aggregators are submitted to the same official review.
from urllib.parse import unquote
from collections import Counter
import unicodedata
ATS = {'tue.varbi.com':'Eindhoven University of Technology','kth.varbi.com':'KTH Royal Institute of Technology'}
for _host,_org in ATS.items():
    EXTERNAL.setdefault(_org,set()).add(_host)
PORTAL_ROOTS.update({'https://tue.varbi.com/':ATS['tue.varbi.com'],
                    'https://www.empa.ch/web/s201/open-positions':'Empa',
                    'https://www.empa.ch/web/s202/open-positions':'Empa'})
SOURCE_SEEDS.update({
 'jobs.ac.uk':['https://www.jobs.ac.uk/search/employer/university-of-bristol/phd',
    'https://www.jobs.ac.uk/search/?jobTypeFacet%5B0%5D=phds&pageSize=25&sortOrder=2&startIndex=0'],
 'Academic Positions':['https://academicpositions.com/jobs/position/phd/field/'+f for f in
                       ('chemistry','physics','materials-science','chemical-engineering','biology','biotechnology')]
})
NEGROLE=re.compile(r'\b(?:post[ -]?doc(?:toral)?|assistant professor|professor|lecturer|technician|internship|postdoctoral fellow|research assistant professor)\b',re.I)
GENERIC=re.compile(r'^(?:job offer|job details|job description|vacancy|apply(?: now)?|view (?:job|vacancy)|more information|details|read more|here|phd student|phd candidate|doctoral research(?:er)?|doctoral fellow)$',re.I)
PROJECT_DETAIL=re.compile(r'/(?:our-projects|research-projects|phd-projects|funded-research-projects|phd-opportunities|research-degrees/research-projects)/[^/]+/?$',re.I)
OFFER_LINK=re.compile(r'/(?:job/view|jobs?|vacature|vacancies|offres/doctorant|lediga-jobb|positions|phd-projects|job-vacancies)/[^/?]+|jobid[:=]|jobofferid=|/what:job/',re.I)
def board_detail(name,url):
    p=urlsplit(url)
    return bool(re.search({'EURAXESS':r'^/jobs/\d+/?$','AcademicTransfer':r'^/(?:en|nl)/jobs/\d+',
        'FindAPhD':r'/phds/project/[^/]+','ScholarshipDB':r'/scholarships-in-[^/]+/[^/]+',
        'PhDScanner':r'/phd-(?:postings|vacancies)/(?!standard/?$)[^/]+',
        'jobs.ac.uk':r'^/job/[^/]+','Academic Positions':r'^/ad/[^/]+/','DAAD':r'/phdgermany/[^/]*(?:detail|offer|position|angebot)[^/]*'}.get(name,r'(?!)'),p.path,re.I))
def source_title(label,url):
    label=' '.join((label or '').split())
    if not label or GENERIC.fullmatch(label):
        slug=unquote(urlsplit(url).path.strip('/').split('/')[-1]).replace('-',' ')
        if len(slug)>14 and doctoral_heading(slug):label=slug
    return label
def plausible(label,url):
    t=source_title(label,url)
    return bool(t and not GENERIC.fullmatch(t) and doctoral_heading(t) and not NEGROLE.search(t)
        and not collective_title(t) and not NONJOB.search(t) and not re.search(r'phdscanner|opportunities worldwide|life as (?:a )?phd',t,re.I))
def owner_of(dest):
    u=canonical(dest)
    if not u:return None
    h=urlsplit(u).hostname
    if h in ATS:return ATS[h]
    # Longest registered host matches before a parent university. Never guess a third-party owner.
    for domain,org in OWNER_DOMAINS:
        if h==domain or h.endswith('.'+domain):return org
    return None
OWNER_DOMAINS=sorted(((d.removeprefix('www.'),n) for n,d in REGISTRY.items()),key=lambda x:-len(x[0]))
def title_key(t):
    return ' '.join(re.findall(r'\w+',unicodedata.normalize('NFKC',t).casefold().replace('ph.d.','phd').replace('_',' ')))
def topic_key(t):
    k=title_key(t)
    return k if len(k)>=34 and len(k.split())>=6 and not GENERIC.fullmatch(t) else ''
def stable_key(url):
    p=urlsplit(url)
    if p.hostname in ATS:
        match=re.search(r'/jobid:(\d+)',unquote(p.path),re.I)
        if match:return p.hostname+'/job/'+match[1]
    return vacancy_key(url)
def unique_leads(rows):
    by_url={}
    for row in rows:
        key=(row[0],stable_key(row[1]))
        if key not in by_url or row[3]!='unknown' or row[5]:by_url[key]=row
    return list(by_url.values())

DEPARTMENT_SEEDS = [('Aalto University', 'chemical engineering', 'https://www.aalto.fi/en/school-of-chemical-engineering'), ('Aalto University', 'chemistry', 'https://www.aalto.fi/en/department-of-chemistry-and-materials-science'), ('Aalto University', 'materials science and engineering', 'https://www.aalto.fi/en/department-of-chemistry-and-materials-science'), ('Aalto University', 'physics', 'https://www.aalto.fi/en/department-of-applied-physics'), ('Aarhus University', 'chemistry', 'https://chem.au.dk/en'), ('Australian National University', 'biology', 'https://biology.anu.edu.au/'), ('Australian National University', 'chemistry', 'https://chemistry.anu.edu.au/'), ('Australian National University', 'physics', 'https://physics.anu.edu.au/'), ('BOKU University', 'materials science and engineering', 'https://boku.ac.at/docservice/doktoratsstudien/doktoratsschulen/build-like-nature-resilient-buildings-materials-and-society-buildnature/faculty'), ('CNRS', 'biology', 'https://carrieres.cnrs.fr/en/job/biology/'), ('Centre for Quantum Spintronics (QuSpin)', 'biology', 'https://www.ntnu.edu/biology/sletvik'), ('Centre for Quantum Spintronics (QuSpin)', 'materials science and engineering', 'https://www.ntnu.edu/physics/research/materials-theory'), ('Centre for Quantum Spintronics (QuSpin)', 'physics', 'https://www.ntnu.edu/physics/positions'), ('Chalmers University of Technology', 'chemical engineering', 'https://www.chalmers.se/en/departments/chem/research/chemical-engineering/'), ('Chalmers University of Technology', 'chemistry', 'https://www.chalmers.se/en/departments/chem/research/chemical-engineering/'), ('Chalmers University of Technology', 'materials science and engineering', 'https://www.chalmers.se/en/research/selected-research-areas/materials-science/'), ('Chalmers University of Technology', 'physics', 'https://www.chalmers.se/en/research/doctoral-studies/graduate-schools/physics/'), ('DTU Chemistry', 'chemistry', 'https://www.kemi.dtu.dk/english'), ('Delft University of Technology', 'biotech engineering', 'https://www.tudelft.nl/tnw/over-faculteit/afdelingen/biotechnology'), ('Delft University of Technology', 'chemical engineering', 'https://www.tudelft.nl/tnw/over-faculteit/afdelingen/chemical-engineering/about-the-department/product-and-process-engineering/vacancies'), ('Delft University of Technology', 'materials science and engineering', 'https://www.tudelft.nl/en/faculty-of-applied-sciences/about-faculty/departments/chemical-engineering/chemical-engineering-new/research/societal-fields/materials-design'), ('Delft University of Technology', 'physics', 'https://www.tudelft.nl/tnw/over-faculteit/afdelingen/chemical-engineering/principal-investigators/bijoy-bera/bera-research-group-interfacial-physics-lab/vacancies'), ('ETH Zurich', 'physics', 'https://www.phys.ethz.ch/the-department/ueber-uns/jobs.html'), ('Forschungszentrum Jülich', 'chemistry', 'https://www.fz-juelich.de/en/research/research-fields/young-scientists/young-excellent-scientist-program/multiphase-chemistry-in-a-changing-climate'), ('Forschungszentrum Jülich', 'materials science and engineering', 'https://www.fz-juelich.de/de/institute/institute-of-energy-materials-and-devices-imd'), ('Ghent University', 'biotech engineering', 'https://www.ugent.be/bw/biotechnology/en/about-us'), ('Heidelberg University', 'biology', 'https://www.bio.uni-heidelberg.de/en/faculty-of-biosciences'), ('Heidelberg University', 'physics', 'https://www.physik.uni-heidelberg.de/'), ('Helsinki Institute of Life Science (HiLIFE)', 'physics', 'https://www.helsinki.fi/en/research/doctoral-school/doctoral-education-pilot/pilot-profiles/graduate-school-particle-and-nuclear-physics'), ('Humboldt University of Berlin', 'chemistry', 'https://www.chemie.hu-berlin.de/'), ('Humboldt University of Berlin', 'physics', 'https://www.physik.hu-berlin.de/'), ('Imperial College London', 'biology', 'https://www.imperial.ac.uk/life-sciences/postgraduate/research/phd-opportunities/eligible-supervisors-/'), ('Imperial College London', 'biotech engineering', 'https://www.imperial.ac.uk/bioengineering/research/'), ('Imperial College London', 'chemical engineering', 'https://www.imperial.ac.uk/chemical-engineering/research/phd-opportunities/'), ('Imperial College London', 'chemistry', 'https://www.imperial.ac.uk/natural-sciences/departments/chemistry/postgraduate/phd/phd-studentships/'), ('Imperial College London', 'physics', 'https://www.imperial.ac.uk/physics/students/postgraduate-admissions/phd-opportunities/'), ('Institut Pasteur', 'biology', 'https://research.pasteur.fr/en/project/primer-methods-series-in-computational-biology/'), ('Institut Polytechnique de Paris', 'biology', 'https://www.ip-paris.fr/en/research/research-departments-laboratories-centers-and-projects/departments/department-biology'), ('Institut Polytechnique de Paris', 'chemical engineering', 'https://www.ip-paris.fr/en/research/research-departments-laboratories-centers-and-projects/departments/department-chemistry-and-chemical-engineering'), ('Institut Polytechnique de Paris', 'chemistry', 'https://www.ip-paris.fr/en/research/research-departments-laboratories-centers-and-projects/departments/department-chemistry-and-chemical-engineering'), ('Institut Polytechnique de Paris', 'physics', 'https://www.ip-paris.fr/en/research/research-departments-laboratories-centers-and-projects/departments/department-physics'), ('Institute of Biotechnology, University of Helsinki', 'biotech engineering', 'https://www.helsinki.fi/en/hilife-helsinki-institute-life-science/units/institute-biotechnology'), ('Institute of Biotechnology, University of Helsinki', 'physics', 'https://www.helsinki.fi/en/research/doctoral-school/doctoral-education-pilot/pilot-profiles/graduate-school-particle-and-nuclear-physics'), ('Institute of Science and Technology Austria (ISTA)', 'biology', 'https://phd.ista.ac.at/biology/'), ('Institute of Science and Technology Austria (ISTA)', 'chemistry', 'https://phd.ista.ac.at/chemistry/'), ('Institute of Science and Technology Austria (ISTA)', 'physics', 'https://phd.ista.ac.at/physics/'), ('Karlsruhe Institute of Technology', 'chemistry', 'https://www.chem-bio.kit.edu/504.php'), ('Karlsruhe Institute of Technology', 'physics', 'https://www.physik.kit.edu/english/index.php'), ("King's College London", 'biology', 'https://www.kcl.ac.uk/bmeis/our-departments/imaging-chemistry-biology'), ("King's College London", 'chemistry', 'https://www.kcl.ac.uk/chemistry'), ("King's College London", 'physics', 'https://www.kcl.ac.uk/physics'), ('LMU Munich', 'biology', 'https://www.med.lmu.de/de/fakultaet/lmu-medizin-international/international-studierende-und-promovierende/institute-of-medical-psychology-and-department-of-molecular-biology/'), ('LMU Munich', 'physics', 'https://www.physik.lmu.de/en/'), ('LUT University', 'physics', 'https://www.lut.fi/en/about-lut/faculties/lut-school-engineering-sciences/physics'), ('Lancaster University', 'chemistry', 'https://www.lancaster.ac.uk/chemistry/'), ('Lancaster University', 'materials science and engineering', 'https://www.lancaster.ac.uk/materials-science/research/'), ('Lancaster University', 'physics', 'https://www.lancaster.ac.uk/physics/study/current-phds/'), ('Leiden University', 'biology', 'https://www.universiteitleiden.nl/onderwijs/opleidingen/master/biology/molecular-genetics-and-biotechnology'), ('Leiden University', 'biotech engineering', 'https://www.universiteitleiden.nl/en/science/chemistry/education/masters-in-biotechnology-msc-programmes'), ('Leiden University', 'chemistry', 'https://www.universiteitleiden.nl/en/science/chemistry/mcbim'), ('Leiden University', 'physics', 'https://careers.universiteitleiden.nl/go/Engelstalige-vacatures/9653701/Index=&facetFilters={"filter1"%3A["The+Faculty+of+Science"]%2C"filter5"%3A["Leiden+Institute+of+Physics"]}&pageNumber=0'), ('Loughborough University', 'chemical engineering', 'https://www.lboro.ac.uk/study/postgraduate/subject-areas/chemical-engineering/'), ('Loughborough University', 'chemistry', 'https://www.lboro.ac.uk/departments/chemistry/'), ('Loughborough University', 'materials science and engineering', 'https://www.lboro.ac.uk/study/postgraduate/research-degrees/phd-opportunities/ai-mechanics-nonwoven-materials/'), ('Loughborough University', 'physics', 'https://www.lboro.ac.uk/departments/physics/'), ('Lund University', 'biology', 'https://www.biology.lu.se/research'), ('Lund University', 'chemistry', 'https://www.kilu.lu.se/en/internal/organisation-and-governance/strategic-plan-department-chemistry'), ('Lund University', 'physics', 'https://www.fysik.lu.se/en/about-us/job-opportunities'), ('National Centre for Scientific Research Demokritos', 'physics', 'https://www.demokritos.gr/institute/institute-of-nuclear-and-particle-physics/'), ('Newcastle University', 'biotech engineering', 'https://www.ncl.ac.uk/engineering/research/bioengineering/'), ('Newcastle University', 'physics', 'https://www.ncl.ac.uk/maths-physics/'), ('Norwegian University of Science and Technology', 'biology', 'https://www.ntnu.edu/biology/sletvik'), ('Norwegian University of Science and Technology', 'materials science and engineering', 'https://www.ntnu.edu/physics/research/materials-theory'), ('Norwegian University of Science and Technology', 'physics', 'https://www.ntnu.edu/physics/positions'), ('Okinawa Institute of Science and Technology', 'biology', 'https://www.oist.jp/research/specialty/biology'), ('Okinawa Institute of Science and Technology', 'biotech engineering', 'https://www.oist.jp/research/specialty/biotechnology'), ('Okinawa Institute of Science and Technology', 'chemistry', 'https://www.oist.jp/research/specialty/chemistry'), ('Okinawa Institute of Science and Technology', 'materials science and engineering', 'https://www.oist.jp/research/specialty/materials-science'), ('Okinawa Institute of Science and Technology', 'physics', 'https://www.oist.jp/research/specialty/physics'), ('Politecnico di Milano', 'physics', 'https://www.polimi.it/en/research/departments/physics'), ('Politecnico di Torino', 'chemical engineering', 'https://www.polito.it/en/education/phd-programmes/phd-programmes/chemical-engineering/students'), ('Politecnico di Torino', 'materials science and engineering', 'https://www.polito.it/en/education/phd-programmes/phd-programmes/physics/research-topics/materials-and-processes-for-micro-nano-technologies'), ('Politecnico di Torino', 'physics', 'https://www.polito.it/en/education/phd-programmes/phd-programmes/physics/students'), ('Queen Mary University of London', 'chemistry', 'https://www.qmul.ac.uk/spcs/chemistry/phdresearch/phd-projects/'), ('Queen Mary University of London', 'materials science and engineering', 'https://www.qmul.ac.uk/spcs/chemistry/phdresearch/phd-projects/nanotechnology-for-programmable-hybrid-materials/'), ('Queen Mary University of London', 'physics', 'https://www.qmul.ac.uk/spcs/physics-and-astronomy/'), ('RWTH Aachen University', 'biology', 'https://www.biologie.rwth-aachen.de/cms/~myc/biologie/lidx/1/'), ('RWTH Aachen University', 'physics', 'https://www.physik.rwth-aachen.de/cms/~mya/physik/lidx/1/'), ('Stockholm University', 'biology', 'https://www.su.se/department-of-molecular-biosciences-the-wenner-gren-institute/'), ('Stockholm University', 'chemistry', 'https://www.su.se/english/divisions/department-of-chemistry'), ('Stockholm University', 'physics', 'https://www.su.se/english/divisions/department-of-physics'), ('Swiss National Supercomputing Centre (CSCS)', 'physics', 'https://www.cscs.ch/science/physics/2017'), ('Technical University of Berlin', 'chemistry', 'https://www.tu.berlin/en/chemie'), ('Technical University of Berlin', 'physics', 'https://www.tu.berlin/en/physik'), ('Technical University of Denmark', 'materials science and engineering', 'https://physics.dtu.dk/research/sections/magnet/research/Superconducting-materials'), ('Technical University of Denmark', 'physics', 'https://physics.dtu.dk/'), ('Technical University of Munich', 'chemistry', 'https://www.nat.tum.de/en/nat/latest/chemistry/browse/9/'), ('Technical University of Munich', 'materials science and engineering', 'https://www.nat.tum.de/en/nat/latest/physics/article/testing-materials-for-fusion-power-plants/'), ('Technical University of Munich', 'physics', 'https://www.nat.tum.de/en/nat/latest/physics/article/opening-of-the-atomistic-modeling-center-amc-at-tum/'), ('Umeå University', 'biology', 'https://www.umu.se/en/department-of-molecular-biology/'), ('Umeå University', 'chemistry', 'https://www.umu.se/en/department-of-chemistry/'), ('Umeå University', 'materials science and engineering', 'https://www.umu.se/en/research/groups/materials/'), ('Umeå University', 'physics', 'https://www.umu.se/en/department-of-physics/'), ('University College London', 'biology', 'https://www.ucl.ac.uk/life-sciences/'), ('University College London', 'biotech engineering', 'https://www.ucl.ac.uk/life-sciences/biosciences/computational-biology/computational-biomedicine-and-biomedical-engineering'), ('University College London', 'chemical engineering', 'https://www.ucl.ac.uk/engineering/chemical-engineering/about/departmental-vacancies'), ('University College London', 'chemistry', 'https://www.ucl.ac.uk/mathematical-physical-sciences/chemistry/vacancies'), ('University College London', 'materials science and engineering', 'https://www.ucl.ac.uk/mathematical-physical-sciences/chemistry/research/materials-future'), ('University College London', 'physics', 'https://www.ucl.ac.uk/mathematical-physical-sciences/physics-astronomy/vacancies'), ('University of Auckland', 'physics', 'https://www.auckland.ac.nz/en/science/about-the-faculty/department-of-physics/about-the-department.html'), ('University of Bath', 'biology', 'https://www.bath.ac.uk/corporate-information/equality-diversity-and-inclusion-in-the-department-of-life-sciences'), ('University of Bath', 'chemical engineering', 'https://www.bath.ac.uk/departments/department-of-chemical-engineering'), ('University of Bath', 'chemistry', 'https://www.bath.ac.uk/projects/department-of-chemistry-research-consortia'), ('University of Bath', 'physics', 'https://www.bath.ac.uk/departments/department-of-physics'), ('University of Bern', 'physics', 'https://www.physik.unibe.ch/index_eng.html'), ('University of Bonn', 'chemistry', 'https://www.uni-bonn.de/de/forschung-lehre/early-career/eine-promotion-planen/spps/bigs-chemistry'), ('University of Bonn', 'physics', 'https://www.uni-bonn.de/de/forschung-lehre/early-career/eine-promotion-planen/spps/bigs-physics-and-astronomy'), ('University of Cambridge', 'biology', 'https://www.biology.cam.ac.uk/'), ('University of Cambridge', 'biotech engineering', 'https://www.cam.ac.uk/jobs/term/department-of-chemical-engineering-and-biotechnology'), ('University of Cambridge', 'chemical engineering', 'https://www.cam.ac.uk/jobs/term/department-of-chemical-engineering-and-biotechnology'), ('University of Cambridge', 'chemistry', 'https://www.cam.ac.uk/jobs/term/yusuf-hamied-department-of-chemistry'), ('University of Cambridge', 'materials science and engineering', 'https://www.cam.ac.uk/jobs/term/department-of-materials-science-and-metallurgy'), ('University of Canterbury', 'materials science and engineering', 'https://www.canterbury.ac.nz/study/uc-graduate-school/future-research-students/research-projects/phd-opportunities-in-the-field-of-materials-science-and-engineer'), ('University of Copenhagen', 'chemistry', 'https://chem.ku.dk/'), ('University of Gothenburg', 'physics', 'https://www.gu.se/en/research/physics-education-research-per'), ('University of Groningen', 'chemical engineering', 'https://www.rug.nl/bachelors/chemical-engineering/'), ('University of Groningen', 'chemistry', 'https://www.rug.nl/bachelors/chemistry/'), ('University of Groningen', 'materials science and engineering', 'https://www.rug.nl/research/zernike/materials-science/'), ('University of Hamburg', 'biology', 'https://www.biologie.uni-hamburg.de/'), ('University of Hamburg', 'chemistry', 'https://www.chemie.uni-hamburg.de/en.html'), ('University of Helsinki', 'physics', 'https://www.helsinki.fi/en/faculty-science/faculty/physics'), ('University of Innsbruck', 'biology', 'https://www.uibk.ac.at/en/faculty-of-biology/'), ('University of Innsbruck', 'chemistry', 'https://www.uibk.ac.at/en/chem-pharm/'), ('University of Innsbruck', 'physics', 'https://www.uibk.ac.at/ionen-angewandte-physik/'), ('University of Lausanne', 'biology', 'https://www.unil.ch/fbm/en/home/menuinst/formation/doctorat/life-sciences/fellowships.html'), ('University of Liverpool', 'biology', 'https://www.liverpool.ac.uk/biosciences/'), ('University of Liverpool', 'chemistry', 'https://www.liverpool.ac.uk/chemistry/'), ('University of Liverpool', 'materials science and engineering', 'https://www.liverpool.ac.uk/materials-design-manufacturing-engineering/'), ('University of Liverpool', 'physics', 'https://www.liverpool.ac.uk/physics/research/particle-physics/postgrad-places/'), ('University of Manchester', 'chemistry', 'https://www.chemistry.manchester.ac.uk/research/facilities/nap-xps/'), ('University of Nottingham', 'chemistry', 'https://www.nottingham.ac.uk/chemistry/index.aspx'), ('University of Nottingham', 'materials science and engineering', 'https://www.nottingham.ac.uk/chemistry/research/themes/materials.aspx'), ('University of Nottingham', 'physics', 'https://www.nottingham.ac.uk/physics/index.aspx'), ('University of Oxford', 'chemistry', 'https://www.chem.ox.ac.uk/jobs'), ('University of Oxford', 'materials science and engineering', 'https://www.materials.ox.ac.uk/vacancies'), ('University of Oxford', 'physics', 'https://www.physics.ox.ac.uk/'), ('University of Patras', 'chemistry', 'https://www.chem.upatras.gr/en/'), ('University of Reading', 'chemistry', 'https://www.reading.ac.uk/chemistry/phd/phd-opportunities'), ('University of Sheffield', 'materials science and engineering', 'https://www.sheffield.ac.uk/materials/postgraduate/phd-research/student-profiles/serkan-dikici'), ('University of Southern Denmark', 'biology', 'https://www.sdu.dk/en/om-sdu/institutter-centre/i_biologi'), ('University of Southern Denmark', 'chemistry', 'https://www.sdu.dk/en/om-sdu/institutter-centre/fysik_kemi_og_farmaci'), ('University of Southern Denmark', 'physics', 'https://www.sdu.dk/en/om-sdu/institutter-centre/fysik_kemi_og_farmaci'), ('University of Surrey', 'biology', 'https://www.surrey.ac.uk/school-biosciences'), ('University of Surrey', 'chemical engineering', 'https://www.surrey.ac.uk/school-chemistry-and-chemical-engineering'), ('University of Surrey', 'chemistry', 'https://www.surrey.ac.uk/school-chemistry-and-chemical-engineering'), ('University of Surrey', 'physics', 'https://www.surrey.ac.uk/school-mathematics-and-physics'), ('University of Sussex', 'biology', 'https://www.sussex.ac.uk/schools/life-sciences'), ('University of Sussex', 'chemistry', 'https://www.sussex.ac.uk/research/explore-our-research/chemistry'), ('University of Sussex', 'physics', 'https://www.sussex.ac.uk/physics/iqt/vacancies/'), ('University of Technology Sydney', 'biology', 'https://www.uts.edu.au/about/faculties/science/life-sciences'), ('University of Technology Sydney', 'biotech engineering', 'https://www.uts.edu.au/about/faculty-engineering-and-information-technology/biomedical-engineering'), ('University of Tokyo', 'physics', 'https://www.phys.s.u-tokyo.ac.jp/en/'), ('University of Vienna', 'biotech engineering', 'https://pharmcog.univie.ac.at/research/biotechnology'), ('University of Vienna', 'physics', 'https://physik.univie.ac.at/'), ('University of Warwick', 'biology', 'https://warwick.ac.uk/fac/sci/chemistry/research/chemical-structural-synthetic-biology'), ('University of Warwick', 'chemistry', 'https://warwick.ac.uk/fac/sci/chemistry/research/energy-materials'), ('University of Warwick', 'materials science and engineering', 'https://warwick.ac.uk/fac/sci/chemistry/research/energy-materials'), ('University of Warwick', 'physics', 'https://warwick.ac.uk/fac/sci/physics/vacancies/'), ('University of York', 'biology', 'https://www.york.ac.uk/biology/'), ('University of York', 'biotech engineering', 'https://www.york.ac.uk/biology/research/industrial-biotechnology/'), ('University of York', 'chemical engineering', 'https://www.york.ac.uk/biology/research/industrial-biotechnology/cracking-chemical-process-catnip/'), ('University of York', 'chemistry', 'https://www.york.ac.uk/chemistry/postgraduate/'), ('University of York', 'materials science and engineering', 'https://www.york.ac.uk/chemistry/research/functional-materials/'), ('University of York', 'physics', 'https://www.york.ac.uk/physics-engineering-technology/'), ('Uppsala University', 'biology', 'https://www.uu.se/en/department/chemistry-for-life-sciences'), ('Uppsala University', 'chemistry', 'https://www.uu.se/en/department/chemistry-for-life-sciences'), ('Uppsala University', 'physics', 'https://www.uu.se/en/department/physics-and-astronomy'), ('Utrecht University', 'biology', 'https://www.uu.nl/en/education/phd-at-the-graduate-school-of-life-sciences'), ('Utrecht University', 'chemistry', 'https://www.uu.nl/en/research/institute-for-sustainable-and-circular-chemistry'), ('Utrecht University', 'materials science and engineering', 'https://www.uu.nl/en/research/debye-institute-for-nanomaterials-science'), ('Utrecht University', 'physics', 'https://www.uu.nl/en/research/institute-for-theoretical-physics')]

# V22: successful historical department entry points and explicitly identified
# recruitment links. Revisit them; past retrieval is not evidence of availability.
NEW_ENTRY_POINTS = {
    'University of Oxford':['https://krishnan.chem.ox.ac.uk/opportunities'],
    'University of Zurich':['https://www.cmszh.uzh.ch/en/Open-PhD-Theses.html'],
    'University of Melbourne':['https://chemistry.unimelb.edu.au/study/graduate-research'],
    'University of Otago':['https://www.otago.ac.nz/chemistry/study/postgraduate'],
    'University of Bonn':['https://www.gradschool.physics.uni-bonn.de/applying/applying-for-phd-in-bonn-or-cologne'],
}
PORTAL_ROOTS.update({u:n for n,urls in NEW_ENTRY_POINTS.items() for u in urls})
SOURCE_SEEDS['EURAXESS'].append('https://euraxess.ec.europa.eu/jobs')
SOURCE_SEEDS['DAAD']=['https://www.daad.de/en/studying-in-germany/phd-studies-research/finding-a-phd-position/']
# Verified public PhD-only entry; the generic jobs page is still checked.
SOURCE_SEEDS['AcademicTransfer'].insert(0,'https://www.academictransfer.com/en/job-type/phd/')
PORTAL_ROOTS['https://emploi.cnrs.fr/']='CNRS'
# Use known institution domains for outbound job links. No third-party scraping
# API, proxy service, authentication, or access-control workaround.
def department_entry(u,t=''):
    p=urlsplit(u)
    text=u+' '+(t or '')
    if not clean_department(u,t) or NOISE.search(text) or JOBTITLE.search(t or '') or re.search(r'/staff/|/researchers/|/profile/|\.pdf$|/publications?/|summer.jobs|head.of.operations|senior.research|professur|professor|/vacancy-overview/[^/]+|/open-positions/[^/]+|/our-staff|/faculty-members|/faculty-affairs|/digital-platforms|/colloqui|/kolloqui|/casestudies|/distinctions|/equality-and-diversity|/research-news|/masters/|/202[0-6]/|202[0-4]-202[0-5]|(?:news|blogs|studerende)\.',u,re.I):return ()
    if len(p.path.split('/'))>11 or not (DEPT_STRUCTURE.search(text) or re.search(r'\bdepartment\b|\bschool\b|\bfaculty\b|学部|研究科|学院|院系',t or '',re.I)):return ()
    return dept_fields(u,t)

def merge_duplicates(rows,latest,body_map):
    # Cross-domain merge needs same institution, specific title, same explicit
    # closing date AND overlapping advertisement text or a shared job reference.
    # No merging on title alone, and no counting another URL's check as a pass.
    def grams(s):
        words=re.findall(r'\w+',s.casefold())
        return set(zip(words,words[1:],words[2:],words[3:],words[4:]))
    def refs(s):
        return set(re.findall(r'(?:reference (?:number|no\.?|id)|vacancy (?:number|id)|job (?:number|id))\s*[:#]?\s*([A-Z0-9][A-Z0-9-]{4,})\b',s,re.I))
    out=[]; groups=defaultdict(list); aliases=[]; url_ids={}
    for row in sorted(rows,key=lambda a:(not a[2].startswith('shortlist'),a[9]!='1,2,3',-a[3],a[1])):
        n,u,b,score,d,f,t=row[:7]
        k=(n,topic_key(t),d)
        if (n,stable_key(u)) in url_ids:
            aliases.append((n,url_ids[n,stable_key(u)][1],u,'same URL identity'))
            continue
        a=body_map.get((n,u),'')
        merged=False
        for other in groups[k]:
            v=other[1]; btext=body_map.get((n,v),'')
            ra,rb=refs(a),refs(btext)
            shared=bool(ra&rb)
            if ra and rb and not shared:continue
            similar=False
            if k[1] and d!='unknown' and ';' not in d and len(a)>500 and len(btext)>500:
                aa,bb=grams(a),grams(btext)
                similar=len(aa&bb)/max(1,min(len(aa),len(bb)))>=.70 and min(len(aa),len(bb))>=70
            if stable_key(u)==stable_key(v) or (f==other[5] and k[1] and d!='unknown' and ';' not in d and (shared or similar)):
                aliases.append((n,v,u,'same URL identity' if stable_key(u)==stable_key(v) else 'same title, deadline and '+('reference number' if shared else 'overlapping advertisement text')))
                merged=True;break
        if not merged:
            groups[k].append(row);out.append(row);url_ids[n,stable_key(u)]=row
    return out,aliases


def extra_assessment(x,body,url):
    t=' '.join(body.split())
    host=urlsplit(url).hostname or ''
    def on(d):return host==d or host.endswith('.'+d)
    def has(pattern):return bool(re.search(pattern,t,re.I))
    status=x['funding_status']
    # Preserve conflicting evidence even when a salary or fee waiver also appears.
    more=evidence(r'not (?:a |an )?fully[ -]funded|(?:funding|award|studentship|scholarship) (?:is )?(?:subject to competition|not secured|not included|available only to)|(?:only (?:available|open) to|limited to) (?:home|UK|EU|domestic)|(?:home|UK|EU|domestic) (?:fee status|students|applicants|candidates) only|overseas (?:students|applicants) (?:must|will need to) pay|funding (?:is )?not guaranteed|not guarantee (?:a )?(?:scholarship|funding)|domestic (?:students|applicants|candidates) only|overseas (?:fee|tuition) (?:difference|shortfall)|no (?:funding|stipend) (?:is )?(?:available|provided)|(?:top.up|partial) (?:award|funding)|(?:must|need to) (?:apply for|obtain) (?:a )?(?:separate|external) scholarship',t)
    x['funding_caveats']+=more
    if x['funding_caveats']:status='conflicting or conditional funding'
    elif on('cnrs.fr') and has(r'FTC Ph\.?D\.? student|contrat doctoral|CDD doctorant') and has(r'(?:duration|durée)\D{0,35}(?:36|48)\s*(?:months|mois)') and has(r'(?:remuneration|rémunération)\s*:?\s*(?:à partir de )?[\d., ]+\s*(?:€|euros?)') and has(r'full time|temps complet'):
        status='salaried doctoral contract with duration'
    elif (on('kth.se') or host=='kth.varbi.com') and has(r'monthly salary according to KTH') and has(r'full.time') and has(r'full.time doctoral education in four years|four years of full.time') and has(r'doctoral student'):
        status='salaried doctoral contract with duration'
    elif host=='tue.varbi.com' and has(r'gross monthly salary') and has(r'fourth and final year|four.year|four years') and has(r'full.time PhD'):
        status='salaried doctoral contract with duration'
    if on('ethz.ch') and status=='full-time multi-year employment; salary unspecified':
        x['salary_reference']='https://ethz.ch/staffnet/en/employment-and-work/employment/salary/fixed-rate-salaries.html'
    x['funding_status']=status
    specific=evidence(r'remuneration\s*:?\s*\d|indicative gross salary|monthly gross salary|gross monthly salary|monthly salary according to|[\d.,]+\s*€\s*gross monthly|fee offset|tuition (?:fee )?waiver|annual stipend',t)
    x['funding_evidence']=list(dict.fromkeys(specific+x['funding_evidence']))[:6]
    patterns=r'following (?:required )?documents|(?:applications?|application package) (?:must|should|shall) (?:include|contain|comprise)|please (?:add|attach|submit|upload) (?:the |your )?following|include (?:the )?following|documents to your application|documents required|please (?:send|submit|attach|upload) (?:a |your )?(?:CV|curriculum vitae)|application (?:documents|package)|how to apply|application procedure|to apply[,]? (?:please|submit|send)'
    pieces=[]
    for m in re.finditer(patterns,t,re.I):
        part=re.split(r'(?:questions about (?:your|the)|how we handle|contact information for|about (?:the )?university|acquisition in response|data protection|equal opportunit|further information about our laboratory|apply now do you|you might also be interested)',t[m.start():m.start()+2100],1,flags=re.I)[0]
        if len(part)>30:pieces.append(part)
    # Choose the application checklist with the strongest document evidence.
    checklist={'CV':r'\bCV\b|curriculum vitae|résumé','cover letter':r'cover(?:ing)? letter|motivation letter|letter of motivation|application letter|motivation statement',
      'transcripts':r'\btranscripts?\b|marks reports?|academic records|diplomas and grades|grade reports?|records of grades',
      'diploma':r'\bdiplomas?\b|degrees? certificates?|certificates? of (?:academic )?degrees?',
      'references':r'\breferees?\b|\breferences\b|recommendation letters?|letters? of recommendation|letters? of reference',
      'language certificate':r'IELTS|TOEFL|certificates? of fulfilled language requirements|proof of (?:English|language)|language certificate|English B2 certificate',
      'publication list':r'publication list|list of (?:your )?publications|CV (?:that )?includes (?:any )?publications',
      'mobility declaration':r'mobility declaration|mobility form|proof of (?:address|residence)',
      'research proposal':r'research proposal|project proposal','research statement':r'research statement|understanding of the research project|statement of research|research interests statement',
      'writing sample':r'writing sample|sample of (?:your )?(?:original )?scientific writing|thesis abstract|abstract of your MSc thesis|representative publications?|technical reports?|brief description of your MSc thesis'}
    # A bibliography or an offer reference is not an application checklist.
    if not pieces:
        x['document_status']='requirements not identified'
        x['application_document_mentions']={k:[] for k in checklist}
        x['application_constraints']=[]
    if pieces:
        section=max(pieces,key=lambda p:(sum(bool(re.search(pat,p,re.I)) for pat in checklist.values()),-len(p)))
        x['application_document_mentions']={k:evidence(pat,section) for k,pat in checklist.items()}
        x['application_section']=section
        x['document_status']='mentions in application section' if any(x['application_document_mentions'].values()) else 'requirements not identified'
        x['application_constraints']=evidence(r'maximum|at most|single PDF|one A4|page limit|mandatory|optional|combined into|certified|translations?|[0-9]+[-–][0-9]+ pages|at least (?:three|two)',section)
    x['deadline_context']=' | '.join(evidence(r'apply by|apply no later|solliciteer uiterlijk|application deadline|last application date|closing date|deadline for applicants',t))
    clocks=set()
    for match in re.finditer(r'apply by|apply no later|closing date|application deadline|last application date',t,re.I):
        clock=re.search(r'(?<![\d:+-])([01]?\d|2[0-3]):([0-5]\d)(?::\d\d)?\s*(am|pm)?',t[match.end():match.end()+85],re.I)
        if clock:
            h,minute,ap=clock.groups()
            h=int(h) if not ap else int(h)%12+12*(ap.lower()=='pm')
            clocks.add(f'{h:02d}:{minute}')
    x['time_warning']='Different closing times appear on the page. Verify the time zone and use the earliest applicable cutoff.' if len(clocks)>1 else ''
    x['freshness_status'],x['publication_date'],x['freshness_evidence']=freshness_details(body,url,x['deadline'])
    x['review_bucket']='evidence review' if x['compatibility_score']>=60 else 'lower score review'
    return x

def review_reasons(x,good,parent_ok,today):
    why=[]
    if x['compatibility_score']<60:why.append('below 60%')
    if set(x['successful_advertisement_passes'])!={1,2,3}:why.append('fewer than three successful advertisement passes')
    if x.get('material_change'):why.append('key evidence varied across checks')
    if not good or not parent_ok:why.append('latest check or linked parent failed')
    d=x['deadline']
    if d=='unknown':why.append('deadline missing')
    elif ';' in d:why.append('multiple dates')
    elif d<=today:why.append('deadline today, check local time' if d==today else 'past deadline')
    if x['funding_status'] not in ('explicit fully funded wording','salaried doctoral contract with duration','tuition and living stipend explicitly covered') or x.get('funding_caveats'):why.append('funding unconfirmed or restricted')
    if x.get('document_status')!='mentions in application section' or not any(x['application_document_mentions'].values()):why.append('document list missing')
    if x['historical_url_flag'] or x.get('collective_call'):why.append('historical or collective page')
    if x.get('freshness_status','').startswith(('stale posting','likely historical')):why.append('stale advertisement evidence; current recruitment not confirmed')
    return why

def collect_changes(c,run,ranked,today,closed,complete,active):
    # A missing result never implies that an advertisement has closed.
    previous={k:(u,n,t,d,sig,last,state) for k,u,n,t,d,sig,last,state in c.execute('SELECT * FROM v21_history')}
    changes=[]; seen=set()
    for row in ranked:
        n,u,b,score,d,f,t=row[:7]
        k=stable_key(u)
        if score<60 and k not in previous:continue
        seen.add(k)
        sig=hashlib.sha256(json.dumps([n,t,score,d,f,row[10],row[16],row[18],row[19],b],ensure_ascii=False).encode()).hexdigest()
        old=previous.get(k)
        state=('new' if previous else 'baseline') if old is None else 'returned' if old[6] in ('expired','closed','not reverified') else 'unchanged' if old[4]==sig else 'changed'
        if not complete:state='partial run'
        elif k in closed:state=closed[k]
        elif not row[14].startswith('advertisement retrieved') or row[9]!='1,2,3':state='not reverified'
        elif d!='unknown' and ';' not in d and d<today:state='expired'
        changes.append((state,n,t,d,u,old[5] if old else '',b))
        if complete:
            c.execute('INSERT OR REPLACE INTO v21_history VALUES (?,?,?,?,?,?,?,?)',(k,u,n,t,d,sig,run,state))
    if not complete:return sorted(changes)
    for k,(u,n,t,d,sig,last,state) in previous.items():
        if k in seen or n not in active:continue
        outcome=closed.get(k,'expired' if d and d!='unknown' and ';' not in d and d<today else 'not reverified')
        if state in ('expired','closed') and k not in closed:continue
        changes.append((outcome,n,t,d,u,last,'previously tracked'))
        if complete:c.execute('UPDATE v21_history SET state=? WHERE identity=?',(outcome,k))
    if complete:c.commit()
    return sorted(changes)


def render_report(path,run,ranked,changes,active,counts,dept,source_coverage,source_leads,complete):
    esc=lambda text:html.escape(str(text),quote=True)
    hits=[r for r in ranked if r[3]>=60]
    valid=[r for r in hits if r[2].startswith('shortlist')]
    manual=[r for r in hits if r not in valid]
    status={stable_key(u):s for s,n,t,d,u,old,b in changes}
    reached=sum(all(counts[n,p]>0 for p in (1,2,3)) for n in active)
    missing=sorted(n for n in active if not all(counts[n,p]>0 for p in (1,2,3)))
    def anchor(url,label):
        return '<a rel="noreferrer" href="'+esc(url)+'">'+esc(label)+'</a>' if canonical(url) else esc(label)
    markup=['''<!doctype html><html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="referrer" content="no-referrer"><meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'; base-uri 'none'; form-action 'none'"><title>Doctoral opportunities</title><style>
    *{box-sizing:border-box}body{font:16px/1.53 system-ui,sans-serif;background:#f6f7f5;color:#182f39;margin:0 auto;padding:32px 5%;max-width:1070px}header{border-top:5px solid #166858}h1{font:2.4em Georgia;margin:15px 0}h2{font-size:1.28em;margin-top:32px}h3{margin:5px 0;line-height:1.3}article{padding:20px;margin:12px 0;background:white;border:1px solid #d6dfdb;border-radius:10px;overflow-wrap:anywhere}a{color:#095e56;text-underline-offset:3px}p{margin:8px 0}small{color:#476272}.stats{display:flex;flex-wrap:wrap;gap:12px 30px;padding:13px 0;border-block:1px solid #c9d6d1}.stats b{font-size:1.55em;display:block}.warn{color:#8e440c}summary{cursor:pointer;color:#115e57}details{margin-top:10px}table{width:100%;border-collapse:collapse;font-size:.93em}td,th{padding:6px;border-bottom:1px solid #d5dfda;text-align:left}nav{display:flex;gap:16px;flex-wrap:wrap} @media print{article{break-inside:avoid}body{padding:0;background:white}nav{display:none}}
    </style><header><p>V22 &nbsp; / &nbsp; '''+esc(run[:10])+' UTC · '+('Final run report' if complete else 'Partial run, verification incomplete')+'</p><h1>Doctoral opportunities</h1></header>']
    markup.append('<div class="stats">'+''.join('<span><b>'+esc(a)+'</b>'+esc(b)+'</span>' for a,b in [(len(valid),'Shortlisted'),(len(manual),'To review'),(str(reached)+'/'+str(len(active)),'Institutions reached in all passes'),(sum(bool(r[3]) and r[0] in active for r in dept),'Department groups reached')])+'</div>')
    markup.append('<p>Scores use your private rules. A paid doctoral contract counts as funding evidence. Check fee obligations, eligibility and closing times on the linked page. Document mentions may include alternatives.</p><nav><a href="#short">Shortlist</a><a href="#review">Manual review</a><a href="#changes">Changes</a><a href="#coverage">Coverage</a></nav>')
    for tag,title,rows in [('short','Shortlist · three successful checks',valid),('review','Manual review · missing or conflicting evidence',manual)]:
        markup.append('<h2 id="'+tag+'">'+title+'</h2>')
        if not rows:markup.append('<p>No entries in this section.</p>')
        for r in sorted(rows,key=lambda a:(a[4]=='unknown',a[4],-a[3])):
            markup.append('<article><small>'+esc(r[0])+' · '+esc(status.get(stable_key(r[1]),'baseline'))+' · '+esc(r[3])+'% match</small><h3>'+anchor(r[1],r[6])+'</h3><p><b>'+esc('Deadline '+r[4])+'</b> · '+esc(r[5])+'</p>')
            if r[24]:markup.append('<p class="warn">'+esc(r[24])+'</p>')
            if r[20]:markup.append('<p class="warn">'+esc(r[20])+'</p>')
            markup.append('<p><b>Documents</b> — '+esc(r[10] or 'Check the portal')+'</p><details><summary>Evidence and application instructions</summary>')
            for label,i in [('Deadline',21),('Funding',12),('Restrictions',16),('Application excerpt',22),('Rolling application',17),('Successful passes',9),('Last assessment in UTC',7)]:
                if r[i]:markup.append('<p><b>'+label+'</b> — '+esc(r[i])+'</p>')
            if r[15]:markup.append(anchor(r[15],'Programme page')+' ')
            if r[23]:markup.append(anchor(r[23],'General salary policy'))
            markup.append('</details></article>')
    near=[r for r in ranked if 50<=r[3]<60]
    markup.append('<h2>Near-threshold opportunities</h2><p>These are outside the 60% filter and are not shortlisted. Review transferable skills manually.</p>')
    for r in sorted(near,key=lambda a:-a[3])[:30]:
        markup.append('<p>'+esc(r[3])+'% · '+esc(r[0])+' · '+anchor(r[1],r[6])+' · '+esc(r[4])+'</p>')
    markup.append('<h2 id="changes">Changes since the last completed run</h2><p>The first run creates a baseline. A failed check does not establish closure.</p>')
    for s,n,t,d,u,old,b in changes:
        if s not in ('unchanged','baseline'):markup.append('<p>'+esc(s)+' · '+esc(n)+' · '+anchor(u,t)+'</p>')
    markup.append('<h2 id="coverage">Coverage and access gaps</h2><p>Coverage is limited by the time budget, known pages and permitted access. A successful visit can be a landing page.</p><details><summary>Institutions without three successful passes ('+str(len(missing))+')</summary>'+esc(' · '.join(missing))+'</details>')
    markup.append('<table><tr><th>Database</th><th>Pages retrieved / attempted</th><th>Unverified leads</th></tr>')
    for name in SOURCE_SEEDS:
        rows=[r for r in source_coverage if r[0]==name and r[3]!='not_attempted']
        markup.append('<tr><td>'+esc(name)+'</td><td>'+str(sum(r[3]=='ok' for r in rows))+' / '+str(len(rows))+'</td><td>'+str(sum(r[0]==name for r in source_leads))+'</td></tr>')
    markup.append('</table><p>See department_registry.csv, department_gaps.csv, duplicate_aliases.csv, linked_application_evidence.csv, department_passes.csv for individual fields, source_matches.csv for possible duplicates and application_evidence.csv for document excerpts.</p></html>')
    path.write_text(''.join(markup),encoding='utf-8')


def source_discovery(end,add_rows):
    """Bounded secondary-source lead discovery, no paid API or bypass.
    Aggregator listings are never treated as official verified vacancies."""
    coverage=[]; leads=[]; official_rows=[]; seen=set()
    budgets=defaultdict(int)
    queues={n:deque((u,'seed',0) for u in us) for n,us in SOURCE_SEEDS.items()}
    for wave in range(5):
        work=[]
        for n,q in queues.items():
            cap=48
            count=0
            while q and budgets[n]<cap and count<12:
                u,label,depth=q.popleft()
                if (n,u) in seen:continue
                if time.monotonic()>=end:break
                seen.add((n,u));budgets[n]+=1;count+=1;work.append((n,u,label,depth))
        if not work or time.monotonic()>=end:break
        with ThreadPoolExecutor(max_workers=5) as pool:
            metadata={(n,u):(label,depth) for n,u,label,depth in work}
            completed=set()
            for result in dispatch_by_host(pool,list(metadata),5,end,[],0,{},direct_fetch):
                n,u=result[:2]; label,depth=metadata[n,u]; completed.add((n,u))
                _,_,stamp,status,detail,body=result
                with LINK_LOCK:
                    links=LINKS.pop((n,u),[])
                    official_rows.extend(SOURCE_OFFICIAL.pop((n,u),[]))
                coverage.append((n,u,stamp,status,detail,len(links),depth))
                if status not in ('ok','thin_content'):continue
                if depth and status=='ok' and board_detail(n,u):
                    heading=body.split('\n',1)[0].removeprefix('TITLE: ').strip()
                    title=heading if plausible(heading,u) and not GENERIC.fullmatch(heading) else source_title(label,u)
                    if plausible(title,u) and not CLOSED.search(body):
                        d,ev=deadline_details(body)
                        leads.append((n,u,title,d,' | '.join(ev),' | '.join(evidence(r'fully funded|salary|stipend|scholarship',body)),'unverified source; country and official advertisement require confirmation'))
                choices=[]
                for _,dest,t,_ in clean_rows(links):
                    if NOISE.search(dest+' '+t):continue
                    kind=source_link_kind(n,dest,t)
                    if board_detail(n,dest):
                        t=source_title(t,dest)
                        if NEGROLE.search(t+' '+urlsplit(dest).path.replace('-',' ')):continue
                        if plausible(t,dest):
                            leads.append((n,dest,t,'unknown','','','discovered link; not independently verified'))
                        if plausible(t,dest) or TOPIC.search(t) or not t or GENERIC.fullmatch(t):
                            choices.append((0 if TOPIC.search(t+' '+dest) else 1,dest,t,depth+1))
                    elif kind in ('pagination','listing') and depth<3:choices.append((2,dest,t,depth+1))
                if depth<3:
                    pagination=sorted({x for x in choices if x[0]==2})[:5]
                    detail=sorted({x for x in choices if x[0]!=2})[:15]
                    queues[n].extend((dest,t,d) for _,dest,t,d in pagination+detail)
            for (n,u),(label,depth) in metadata.items():
                if (n,u) not in completed:coverage.append((n,u,'','not_attempted','source runtime budget',0,depth))
    # Explicit coverage for sources not attempted if time budget ran out.
    for n,us in SOURCE_SEEDS.items():
        for u in us:
            if (n,u) not in seen:coverage.append((n,u,'','not_attempted','budget',0,0))
    pending=set((row[0],row[1]) for row in coverage)
    for n,q in queues.items():
        for u,label,depth in q:
            if (n,u) not in pending:
                coverage.append((n,u,'','not_attempted','source pagination or runtime budget',0,depth))
                pending.add((n,u))
    # Deduplicate by source URL, preferring fetched records.
    combined={}
    for row in leads:
        k=row[:2]
        if k not in combined or row[-1].startswith('unverified source'):combined[k]=row
    add_rows(official_rows)
    for org,u,t,_ in clean_rows(official_rows):
        combined[('official link',u)]=('official link',u,t,'unknown','','','institution link from secondary source; verification pending: '+org)
    return coverage,list(combined.values())


def dispatch_by_host(pool,queue,workers,end,retries,phase,watched,fetcher=None):
    if fetcher is None:fetcher=fetch
    # No batch barrier: one active request per host, refill when any finishes.
    # Preserve order within each host; no unbounded executor backlog.
    groups=defaultdict(deque)
    for item in queue:
        groups[urlsplit(item[1]).hostname].append((item,0))
    ready=deque(groups); pending={}
    while ready or pending:
        while ready and len(pending)<workers and time.monotonic()<end:
            host=ready.popleft()
            if not groups[host]:continue
            item,attempt=groups[host].popleft()
            pending[pool.submit(fetcher,item)]=(host,item,attempt)
        if not pending:break
        done,_=wait(pending,return_when=FIRST_COMPLETED)
        for f in done:
            host,item,attempt=pending.pop(f)
            result=f.result()
            status,detail=result[3:5]
            transient=status=='error' and bool(re.search(r'timed out|timeout|connection reset|connection aborted|remote end closed|502|503|504',detail,re.I))
            if transient and not attempt and (item in watched or phase==3) and time.monotonic()+25<end:
                retries.append((phase,*item,status,detail,'retry scheduled'))
                groups[host].appendleft((item,1))
            else:
                if attempt:
                    retries.append((phase,*item,status,detail,'retry result'))
                yield result
            if groups[host]:ready.append(host)


# V23: directory coverage, multilingual discovery and vacancy freshness.
DIRECTORY_PATH = re.compile(r'/(?:departments|faculties|schools|institutes|academic-units|facultes|facultés|fakultaeten|fakultäten|fachbereiche|dipartimenti|departamentos|facultades|research-groups|research-units|research-centres|afdelingen|institutioner|institutter)/?$', re.I)
DIRECTORY_LABEL = re.compile(r'^(?:our |all |academic |scientific )?(?:departments|faculties|schools|institutes|research groups|research units|research centres|research centers|academic units|fachbereiche|fakultäten|départements|facultés|dipartimenti|departamentos|学部一覧|研究科一覧|研究所一覧|院系设置|院系一览|机构设置|研究机构)$',re.I)
IRRELEVANT_DEPT = re.compile(r'/bachelors?/|/undergraduates?/|/student-profiles?/|/publications?/|/research-news/|/news/|/people/|/alumni/|/courses/|/facilities/|/career-guidance|/staff/|/events/|/family-matters/|/school-of-(?:law|business|economics|education|music|history)|/faculty-of-(?:law|business|economics|education|music|history)',re.I)
LOCAL_FIELDS = {
 'chemistry':r'化学|化學|化学系|化学科|応用化学|应用化学|scheikunde|kemisk',
 'physics':r'物理|物理学|物理學|物理系|natuurkunde',
 'chemical engineering':r'化学工学|化学工程|化工|化学与化工|chemische technologie|chemische techniek',
 'materials science and engineering':r'材料科学|材料科學|材料工学|材料工程|材料学|materialkunde|materiaalkunde',
 'biology':r'生物学|生物學|生物科学|生命科学|生命科學|生命理学|levenswetenschappen',
 'biotech engineering':r'生物工程|生物技术|生物技術|生物工学|生命工学|バイオ|biotechnologie',
}
for field,pattern in LOCAL_FIELDS.items():
    DEPT_PATTERNS[field]+='|'+pattern
DEPT_STRUCTURE=re.compile(DEPT_STRUCTURE.pattern+r'|学部|研究科|学科|学院|學院|系所|院系|研究所|研究中心|departement|fachbereich|dipartimento|departamento|fakult|faculté',re.I)
RELEVANT=re.compile(RELEVANT.pattern+r'|学部|研究科|研究室|研究所|学科|学院|院系|招聘|招生|博士|募集|公募|研究員|研究生|研究中心|departement|fachbereich|dipartimento|departamento|facultés?|fakultät|research units|academic units|research centres|research centers',re.I)
RECRUIT=re.compile(RECRUIT.pattern+r'|博士.{0,12}(?:招生|招聘|募集|公募|課程)|博士研究生|博士后?招聘|応募|求人|募集要項|招募|职位|招生简章',re.I)
PHD=re.compile(PHD.pattern+r'|博士(?!后|後)|博士課程|博士研究生|博士生',re.I)
FUND=re.compile(FUND.pattern+r'|奖学金|獎學金|奨学金|給与|津貼|津贴|生活费|学费减免',re.I)
TOPIC=re.compile(TOPIC.pattern+r'|分子动力学|分子動力学|分子模拟|分子シミュレーション|计算化学|計算化学|纳米流体|ナノ粒子|纳米颗粒|粗粒化|粗视化|自由能|材料模拟|第一性原理',re.I)

def directory_candidate(url,title=''):
    p=urlsplit(url)
    return not IRRELEVANT_DEPT.search(p.path) and not NOISE.search(p.path) and not p.query and bool(DIRECTORY_PATH.search(p.path) or DIRECTORY_LABEL.fullmatch(' '.join((title or '').split())))

def clean_department(url,title=''):
    p=urlsplit(url)
    # Keep recruiting pages and department homepages, not student profiles,
    # undergraduate course pages or individual publication records.
    return not IRRELEVANT_DEPT.search(p.path) and not directory_candidate(url,title) and not NOISE.search(p.path) and not NEGROLE.search(title or '') and len(p.path.split('/'))<=11

def trim_advertisement(body,title):
    # Some CMS pages put institution-wide marketing text ahead of an offer.
    # Only trim when we see an explicit offer-detail landmark followed by an
    # exact repeated advertisement title. Keep all post-title application text.
    if not title or not doctoral_heading(title):return body
    lines=body.splitlines()
    for i,line in enumerate(lines[1:],1):
        if not re.fullmatch(r'offer detail|job details|vacancy details|advertisement details|position details',line.strip(),re.I):continue
        for j in range(i+1,min(i+8,len(lines))):
            if title_key(lines[j])==title_key(title):
                tail=lines[j+1:]
                for k,v in enumerate(tail):
                    if k>5 and re.fullmatch(r'publications\s+20\d{2}|related (?:jobs|vacancies)|other (?:jobs|vacancies)',v.strip(),re.I):
                        tail=tail[:k];break
                return 'TITLE: '+title+'\n'+'\n'.join(tail)
    return body

def publication_evidence(body):
    # Only explicit posting labels; never infer publication from references.
    text=' '.join(body.split())
    values={}
    for m in re.finditer(r'\b(?:datePosted|advertisement publication date|date posted|posting date|published on|date of publication|advertised on|date of posting|publication date|last published)\s*[:：]?\s*',text,re.I):
        match=DATE_TOKEN.match(text,m.end())
        if match:
            d=parse_date(match.group())
            if d:values[str(d)]=text[m.start():match.end()]
    return sorted(values),list(values.values())

def freshness_details(body,url,deadline,today=None):
    today=today or datetime.datetime.now(datetime.timezone.utc).date()
    dates,ev=publication_evidence(body)
    # A specific clearly labelled past start date is weak evidence, not closure.
    starts=[]
    text=' '.join(body.split())
    for m in re.finditer(r'\b(?:(?:expected|anticipated|preferred|indicative|proposed)\s+(?:starting|start)\s+date|expected to start(?: on| in)?)\s*[:：]?\s*|\b(?:starting|start) date\s*[:：]\s*',text,re.I):
        d=DATE_TOKEN.match(text,m.end())
        if d and parse_date(d.group()):starts.append(str(parse_date(d.group())))
        else:
            mon=re.match(r'([^\W\d_]+)\s+(20\d{2})\b',text[m.end():],re.I)
            if mon and mon[1].lower() in MONTHS:
                starts.append(str(datetime.date(int(mon[2]),MONTHS[mon[1].lower()],1)))
    old_post=bool(dates and (today-datetime.date.fromisoformat(dates[-1])).days>365)
    old_start=bool(starts and all((today-datetime.date.fromisoformat(v)).days>120 for v in starts))
    current=deadline!='unknown' and ';' not in deadline and deadline>str(today)
    if old_post or old_start:
        state='stale posting evidence; verify renewed call' if current else 'likely historical; current opening not established'
    elif current:state='future labelled deadline; posting date may be unknown'
    elif dates and (today-datetime.date.fromisoformat(dates[-1])).days<=90:state='recent posting; deadline not independently established'
    else:state='freshness unconfirmed'
    return state,'; '.join(dates), ' | '.join(ev+['stated start: '+x for x in starts])


def main():
    run=now()
    final_dir=Path('reports'); final_dir.mkdir(exist_ok=True)
    # Clear only our own prior generated outputs; never delete existing legacy reports.
    for name in ('positions.csv','troubleshooting.zip'):
        (final_dir/name).unlink(missing_ok=True)
    # Detailed CSVs are temporary; only two new user-facing files are published.
    staging=tempfile.TemporaryDirectory(prefix='phd-report-')
    out=Path(staging.name)
    c=sqlite3.connect('search.sqlite')
    c.executescript("""
    CREATE TABLE IF NOT EXISTS v21_history(identity TEXT PRIMARY KEY,url TEXT,name TEXT,title TEXT,deadline TEXT,signature TEXT,last_seen TEXT,state TEXT);
    CREATE TABLE IF NOT EXISTS v5_inventory(name TEXT,url TEXT,title TEXT,snippet TEXT,PRIMARY KEY(name,url));
    CREATE TABLE IF NOT EXISTS visits(run TEXT,pass INTEGER,name TEXT,url TEXT,stamp TEXT,status TEXT,detail TEXT);
    CREATE TABLE IF NOT EXISTS leads(run TEXT,name TEXT,url TEXT,excerpt TEXT,PRIMARY KEY(run,name,url));
    CREATE TABLE IF NOT EXISTS v5_discovery(run TEXT,name TEXT,status TEXT,detail TEXT);
    CREATE TABLE IF NOT EXISTS v5_candidates(run TEXT,name TEXT,url TEXT,deadline TEXT,funding_evidence TEXT,status TEXT,PRIMARY KEY(run,name,url));
    CREATE TABLE IF NOT EXISTS v8_assessments(run TEXT,name TEXT,url TEXT,assessment TEXT,cleaned_text TEXT,PRIMARY KEY(run,name,url));
    CREATE TABLE IF NOT EXISTS v10_state(name TEXT,url TEXT,stamp TEXT,status TEXT,body_hash TEXT,PRIMARY KEY(name,url));
    CREATE TABLE IF NOT EXISTS v10_plan(run TEXT,phase INTEGER,name TEXT,url TEXT,PRIMARY KEY(run,phase,name,url));
    CREATE TABLE IF NOT EXISTS v16_results(run TEXT,name TEXT,url TEXT,phase INTEGER,decision TEXT,reason TEXT,PRIMARY KEY(run,name,url,phase));
    CREATE TABLE IF NOT EXISTS v17_watch(name TEXT,url TEXT,score INTEGER,title TEXT,deadline TEXT,first_seen TEXT,last_seen TEXT,PRIMARY KEY(name,url));
    CREATE TABLE IF NOT EXISTS v17_links(name TEXT,parent TEXT,child TEXT,kind TEXT,label TEXT,last_seen TEXT,PRIMARY KEY(name,parent,child));
    """)
    c.executescript('CREATE INDEX IF NOT EXISTS v21_links_child ON v17_links(name,child,last_seen); CREATE INDEX IF NOT EXISTS v21_visits_run ON visits(run,name,url,pass); CREATE INDEX IF NOT EXISTS v21_assessment_run ON v8_assessments(run);')
    c.execute('CREATE TABLE IF NOT EXISTS v22_departments(name TEXT,field TEXT,url TEXT,origin TEXT,last_success TEXT,PRIMARY KEY(name,field,url))')
    c.execute('CREATE TABLE IF NOT EXISTS v23_archive(name TEXT,url TEXT,reason TEXT,checked TEXT,PRIMARY KEY(name,url))')
    archived={(n,u):(reason,checked) for n,u,reason,checked in c.execute('SELECT name,url,reason,checked FROM v23_archive')}
    names=list(REGISTRY)
    limit=max(1,int(os.getenv('SEARCH_LIMIT',str(len(names)))))
    full_run=limit>=min(EUROPE_COUNT,len(names)) or limit>=len(names)
    active=set(names if full_run else names[:limit])
    roots=defaultdict(set)
    for n,d in REGISTRY.items():
        roots[n].add('https://'+d+'/')
        if d.count('.')==1 or (d.endswith('.ac.uk') and d.count('.')==2): roots[n].add('https://www.'+d+'/')
    for u,n in PORTAL_ROOTS.items():
        if n in REGISTRY: roots[n].add(u)
    if Path('targets.csv').exists():
        with open('targets.csv',encoding='utf-8-sig',newline='') as f:
            for x in csv.DictReader(f):
                n=ALIASES.get(x.get('name',''),x.get('name',''))
                u=canonical(x.get('url',''))
                if n in REGISTRY and u and allowed_host(n,urlsplit(u).hostname,REGISTRY[n]):
                    roots[n].add(u)
    # Persist known department entry points separately from job listings.
    for n,f,u in DEPARTMENT_SEEDS:
        if n in REGISTRY and allowed_host(n,urlsplit(u).hostname,REGISTRY[n]):
            c.execute('INSERT OR IGNORE INTO v22_departments VALUES (?,?,?,?,?)',(n,f,u,'historical successful retrieval; recheck required',''))
    # Copy historical alias inventory without deleting original rows.
    for old,new in ALIASES.items():
        if old!=new:
            c.execute('INSERT OR IGNORE INTO v5_inventory SELECT ?,url,title,snippet FROM v5_inventory WHERE name=?',(new,old))
    def add_rows(rows):
        safe=[]
        for n,u,t,sn in clean_rows(rows):
            if n in REGISTRY and allowed_host(n,urlsplit(u).hostname,REGISTRY[n]):
                safe.append((n,u,(t or '')[:500],(sn or '')[:1000]))
        c.executemany("""INSERT INTO v5_inventory VALUES (?,?,?,?) ON CONFLICT(name,url) DO UPDATE SET
          title=CASE WHEN (v5_inventory.title IS NULL OR trim(v5_inventory.title)='' OR v5_inventory.title IN ('Official listing seed','Institution homepage')) AND length(excluded.title)>0 THEN excluded.title ELSE v5_inventory.title END,
          snippet=CASE WHEN (v5_inventory.snippet IS NULL OR trim(v5_inventory.snippet)='') AND length(excluded.snippet)>0 THEN excluded.snippet ELSE v5_inventory.snippet END""",safe)
    add_rows((n,u,'Institution homepage' if u=='https://'+REGISTRY[n]+'/' else 'Official listing seed','seed') for n,us in roots.items() for u in us)
    for n,f,u in c.execute('SELECT name,field,url FROM v22_departments'):
        if n in REGISTRY:add_rows([(n,u,f+' department recruitment entry','department registry')])
    # Import all historical high-match advertisements, not just last run.
    # Expired dates remain in the watch report but are excluded from daily priority.
    for n,u,stamp,raw in c.execute('SELECT name,url,run,assessment FROM v8_assessments ORDER BY run'):
        try:
            a=json.loads(raw); score=int(a.get('compatibility_score',0))
            if n not in REGISTRY or score<60 or NONJOB.search(a.get('title','') or ''):continue
            u=canonical(u)
            if not u or not allowed_host(n,urlsplit(u).hostname,REGISTRY[n]):continue
            c.execute("""INSERT INTO v17_watch VALUES (?,?,?,?,?,?,?) ON CONFLICT(name,url) DO UPDATE SET score=excluded.score,title=excluded.title,deadline=excluded.deadline,last_seen=excluded.last_seen WHERE excluded.last_seen>=v17_watch.last_seen""",(n,u,score,a.get('title',''),a.get('deadline','unknown'),stamp,stamp))
        except (ValueError,TypeError,KeyError):continue
    today=str(datetime.datetime.now(datetime.timezone.utc).date())
    def watch_rows():
        return {(n,u):(score,title,d) for n,u,score,title,d in c.execute('SELECT name,url,score,title,deadline FROM v17_watch') if n in active and (not d or d=='unknown' or any(x>=today for x in d.split('; '))) and ((n,u) not in archived or (datetime.date.fromisoformat(today)-datetime.date.fromisoformat(archived[n,u][1][:10])).days>=7)}
    watched=watch_rows()
    add_rows((n,u,t,'V17 historical match') for (n,u),(_,t,_) in watched.items())
    c.commit()
    closed={}; live_edges=set(); highlighted=set(); fresh_links=set(); directory_hits=defaultdict(set)
    validation=[]; provenance=[]; portal_checks=[]; source_coverage=[]; source_leads=[]
    identities={}; body_keys={}; latest={}; good={}; valid_passes=defaultdict(set)
    signatures=defaultdict(set)
    visits_by={}
    evidence_bodies={}; guide_links=defaultdict(set); guide_bodies={}
    current_bodies={}; document_rows=[]; regional_calls={}; retries=[]; source_parent={}; phase_counts=defaultdict(int)
    def write_csv(file,header,rows):
        with open(out/(file+'.csv'),'w',newline='',encoding='utf-8') as f:
            # Text that spreadsheet software might interpret as a formula is quoted.
            def safe(v):
                if isinstance(v,str) and v.lstrip().startswith(('=','+','-','@')):return "'"+v
                return v
            w=csv.writer(f);w.writerow(header);w.writerows(tuple(safe(v) for v in row) for row in rows)
    def sql_csv(file,sql,args=()):
        cur=c.execute(sql,args);write_csv(file,[x[0] for x in cur.description],cur)
    def log_discovery(n,status,detail):
        c.execute('INSERT INTO v5_discovery VALUES (?,?,?,?)',(run,n,status,detail))
    def record(phase,result):
        n,u,stamp,status,detail,body=result
        print(phase,status,n,u,detail,flush=True) # workflow redirects this into encrypted diagnostics
        c.execute('INSERT INTO visits VALUES (?,?,?,?,?,?,?)',(run,phase,n,u,stamp,status,detail))
        visits_by[n,u,phase]=status
        phase_counts[n,phase]+=1
        digest=hashlib.sha256(body.encode()).hexdigest() if status=='ok' else ''
        c.execute('INSERT OR REPLACE INTO v10_state VALUES (?,?,?,?,?)',(n,u,stamp,status,digest))
        with LINK_LOCK: links=LINKS.pop((n,u),[])
        add_rows(links)
        if status=='ok':
            # Learn only directly retrieved plausible department entry URLs.
            row=c.execute('SELECT title FROM v5_inventory WHERE name=? AND url=?',(n,u)).fetchone()
            retrieved_title=body.split('\n',1)[0].removeprefix('TITLE: ') if body.startswith('TITLE: ') else ''
            for f in department_entry(u,retrieved_title or (row[0] if row else '')):
                c.execute('INSERT INTO v22_departments VALUES (?,?,?,?,?) ON CONFLICT(name,field,url) DO UPDATE SET last_success=excluded.last_success',(n,f,u,'retrieved department candidate',run))
            if support_kind(u,'')=='application_guide' or (n,u) in guide_links:
                guide_bodies[n,u]=body[:30000]
        if CLOSED.search(body[:800]) and status=='ok':closed[stable_key(u)]='closed'
        for _,dest,label,_ in clean_rows(links):
            kind=support_kind(dest,label) or source_link_kind(n,dest,label)
            if kind=='application_guide' and status=='ok' and allowed_host(n,urlsplit(dest).hostname,REGISTRY[n]) and dest!=u:
                guide_links[n,dest].add(u)
            if kind=='project_document' and status=='ok':live_edges.add((n,u,dest,phase))
            if status=='ok' and (u in roots[n] or directory_candidate(u) or RECRUIT.search(u+' '+body.split('\n',1)[0])):
                if kind=='advertisement' and plausible(label,dest) and not NEGROLE.search(label):
                    fresh_links.add((n,dest))
                if clean_department(dest,label) and department_entry(dest,label):
                    directory_hits[n].add(dest)
            if kind=='advertisement' and plausible(label,dest) and (TOPIC.search(label+' '+dest) or urlsplit(dest).hostname in ATS):highlighted.add((n,dest))
            if kind: provenance.append((n,u,dest,label,kind))
            if kind in ('project_document','application_guide') and allowed_host(n,urlsplit(dest).hostname,REGISTRY[n]):
                c.execute('INSERT OR REPLACE INTO v17_links VALUES (?,?,?,?,?,?)',(n,u,dest,kind,label,run))
        if u in roots[n] or url_class(u)=='portal':
            portal_checks.append((n,u,u,status,detail,len(links)))
        # Every previously accepted candidate that cannot be rechecked is downgraded.
        if (n,u) in latest and status!='ok':
            good[n,u]=False
        if n in REGIONAL_NAMES and status=='ok' and not regional_project_path(u) and PHD.search(body) and FUND.search(body):
            d,ev=deadline_details(body)
            regional_calls[n,u]=(REGIONAL_ROOTS[n][0],n,u,body.split('\n',1)[0].removeprefix('TITLE: '),d,' | '.join(ev),' | '.join(evidence(r'fully funded|tuition|stipend|scholarship',body)),'programme/scholarship lead; individual project and award not established',phase)
        if status!='ok':
            current_bodies.pop((n,u),None)
            c.commit();return
        # A project PDF only inherits common application information from a
        # freshly retrieved parent with a current explicit project link.
        parents=c.execute("SELECT parent,kind,label FROM v17_links WHERE name=? AND child=? AND last_seen=?",(n,u,run)).fetchall()
        project_src=''
        for par,kind,label in parents:
            if kind=='project_document' and (n,par) in current_bodies and (n,par,u,phase) in live_edges:
                parent_body=current_bodies[n,par]
                enhanced=project_body(body,parent_body)
                if enhanced and not CLOSED.search(parent_body) and PHD.search(parent_body) and (HIRING.search(parent_body) or strict_deadline(parent_body)!='unknown'):
                    project_src=par;body=enhanced;source_parent[n,u]=par;break
        if parents:
            document_rows.append((n,u,phase,project_src or parents[0][0],'project-specific evidence extracted' if project_src else 'document retrieved; not an individual project or parent not current'))
        if parents and not project_src and not (body.startswith('TITLE: ') and JOBTITLE.search(body.split('\n',1)[0])):
            good[n,u]=False
            c.commit();return
        title_row=c.execute('SELECT title FROM v5_inventory WHERE name=? AND url=?',(n,u)).fetchone()
        title=title_row[0] if title_row else ''
        heading=body.split('\n',1)[0].removeprefix('TITLE: ').strip() if body.startswith('TITLE: ') else title
        if doctoral_heading(heading) or any(support_kind(dest,label)=='project_document' for _,dest,label,_ in links):
            current_bodies[n,u]=body[:100000]
        if not (doctoral_heading(heading) or (n,u) in latest or url_class(u,title)=='vacancy' or regional_project_path(u) or (n in REGIONAL_NAMES and PHD.search(heading) and RECRUIT.search(heading))):
            c.commit();return
        decision,reason=validate_identity(body,title,u)
        if decision=='archive' and reason in ('deadline elapsed','explicit closure'):
            closed[stable_key(u)]='expired' if reason=='deadline elapsed' else 'closed'
            archived[n,u]=(reason,run)
            c.execute('INSERT OR REPLACE INTO v23_archive VALUES (?,?,?,?)',(n,u,reason,run))
        if decision=='accepted':
            closed.pop(stable_key(u),None)
            if (n,u) in archived:
                archived.pop((n,u),None)
                c.execute('DELETE FROM v23_archive WHERE name=? AND url=?',(n,u))
        # Collective programme pages remain manual-review parents, not a single
        # high-scoring project. Individual PDF children are assessed separately.
        collective=collective_title(heading)
        if collective and not project_src and decision=='accepted': reason='collective call; funding and score require project-specific verification'
        key=stable_key(u)
        # Exact identity or identical normalized advertisement body, not
        # generic titles or shared listing paths.
        existing=identities.get((n,key)) or body_keys.get((n,digest))
        if decision=='accepted' and existing and existing!=u:
            decision,reason='duplicate','same job URL identity or identical advertisement'
        validation.append((n,u,key,decision,reason,phase))
        c.execute('INSERT OR REPLACE INTO v16_results VALUES (?,?,?,?,?,?)',(run,n,u,phase,decision,reason))
        if decision!='accepted':
            good[n,u]=False
            if (n,u) in latest: latest[n,u]['live_status']=reason
            c.commit();return
        cand=classify(body,title,u)
        if not cand:
            good[n,u]=False;c.commit();return
        identities[n,key]=u;body_keys[n,digest]=u
        x=assess(body,title,u,cand)
        valid_passes[n,u].add(phase)
        x['last_checked']=stamp;x['verification_pass']=phase
        x['project_source_parent']=project_src
        x['collective_call']=collective and not project_src
        signatures[n,u].add((title_key(x['title']),x['deadline'],x['funding_status'],x['compatibility_score']>=60,
                              tuple(sorted(k for k,v in x['application_document_mentions'].items() if v)),project_src))
        x['material_change']=len(signatures[n,u])>1
        if x['compatibility_score']>=60 or (n,u) in watched:
            c.execute("INSERT INTO v17_watch VALUES (?,?,?,?,?,?,?) ON CONFLICT(name,url) DO UPDATE SET score=excluded.score,title=excluded.title,deadline=excluded.deadline,last_seen=excluded.last_seen",(n,u,x['compatibility_score'],x['title'],x['deadline'],run,run))
        x['successful_advertisement_passes']=sorted(valid_passes[n,u])
        x['live_status']='advertisement retrieved; application eligibility not confirmed'
        x['rechecked_in_pass3']=phase==3 and valid_passes[n,u]=={1,2,3}
        latest[n,u]=x;good[n,u]=True
        evidence_bodies[n,u]=body[:30000]
        # Only guides directly linked by a promising advertisement get priority.
        if x['compatibility_score']>=50:
            guide=x.get('salary_reference','')
            if guide and allowed_host(n,urlsplit(guide).hostname,REGISTRY[n]):
                guide_links[n,guide].add(u)
                add_rows([(n,guide,'General salary policy','supporting guidance')])
            highlighted.update((n,g) for (org,g),parents in guide_links.items() if org==n and u in parents)
        c.execute('INSERT OR REPLACE INTO v8_assessments VALUES (?,?,?,?,?)',(run,n,u,json.dumps(x,ensure_ascii=False),body[:100000]))
        c.execute('INSERT OR REPLACE INTO v5_candidates VALUES (?,?,?,?,?,?)',(run,n,u,*cand))
        m=TOPIC.search(body)
        excerpt=body[max(0,m.start()-900):m.end()+1800] if m else body[:2700]
        c.execute('INSERT OR REPLACE INTO leads VALUES (?,?,?,?)',(run,n,u,excerpt))
        c.commit()
    def report(complete=False):
        today=str(datetime.datetime.now(datetime.timezone.utc).date())
        # Keep legacy reports and add an explicit, evidence-backed shortlist.
        for file,sql,args in [
            ('assessments','SELECT * FROM v8_assessments WHERE run=?',(run,)),
            ('candidates','SELECT * FROM v5_candidates WHERE run=?',(run,)),
            ('inventory','SELECT * FROM v5_inventory',()),
            ('visits','SELECT * FROM visits WHERE run=?',(run,)),
            ('unverified_leads','SELECT * FROM leads WHERE run=?',(run,)),
            ('discovery','SELECT * FROM v5_discovery WHERE run=?',(run,)),
            ('coverage',"SELECT i.name,i.url,p.n AS pass,COALESCE(v.status,'not_attempted') AS status FROM v5_inventory i CROSS JOIN (SELECT 1 n UNION ALL SELECT 2 UNION ALL SELECT 3) p LEFT JOIN visits v ON v.name=i.name AND v.url=i.url AND v.pass=p.n AND v.run=?",(run,)),
            ('planned_coverage',"SELECT p.phase,p.name,p.url,COALESCE(v.status,'not_attempted') FROM v10_plan p LEFT JOIN visits v ON p.run=v.run AND p.phase=v.pass AND p.name=v.name AND p.url=v.url WHERE p.run=?",(run,))]:
            sql_csv(file,sql,args)
        write_csv('regional_funding_calls',['region','institution','url','title','deadline','deadline_evidence','funding_evidence','status','pass'],regional_calls.values())
        write_csv('retry_log',['pass','institution','url','status','detail','event'],retries)
        write_csv('source_coverage',['source','url','checked','status','detail','links','depth','pass'],source_coverage)
        write_csv('source_summary',['source','attempted','successful','blocked_or_failed','unverified_leads','status'],((n,sum(row[0]==n and row[3]!='not_attempted' for row in source_coverage),sum(row[0]==n and row[3]=='ok' for row in source_coverage),sum(row[0]==n and row[3] not in ('ok','not_attempted') for row in source_coverage),sum(row[0]==n for row in source_leads),'leads require official verification' if any(row[0]==n for row in source_leads) else 'no verified extraction; access may be incomplete') for n in SOURCE_SEEDS))
        write_csv('source_access_diagnostics',['source','pass','url','status','detail','next_action'],((n,phase,u,st,detail,'retry permitted public feed or official institution listings; do not bypass restrictions' if st in ('blocked','rate_limited','error','redirect_external') else 'inspect extraction; no result count inferred' if st!='ok' else 'successful retrieval only; completeness unknown') for n,u,stamp,st,detail,links,depth,phase in source_coverage))
        write_csv('aggregator_leads',['source','url','title','deadline','deadline_evidence','funding_evidence','verification_status'],source_leads)
        write_csv('vacancy_validation',['name','url','identity','decision','reason','phase'],validation)
        write_csv('vacancy_provenance',['institution','source_page','destination','label','kind'],provenance)
        write_csv('portal_coverage',['institution','root','page','status','detail','links'],portal_checks)
        write_csv('discovery_strategies',['institution','strategy','status','detail'],((n,d.split(':',1)[0],st,d) for n,st,d in c.execute('SELECT name,status,detail FROM v5_discovery WHERE run=?',(run,))))
        write_csv('recruitment_inventory',['name','url','class','last_checked','last_status','body_hash'],((n,u,url_class(u,t,sn),stamp,status,h) for n,u,t,sn,stamp,status,h in c.execute('SELECT i.name,i.url,i.title,i.snippet,s.stamp,s.status,s.body_hash FROM v5_inventory i LEFT JOIN v10_state s ON i.name=s.name AND i.url=s.url')))
        header=['name','url','review_bucket','score','deadline','funding_status','title','last_checked','verification_pass','successful_advertisement_passes','application_documents','deadline_evidence','funding_evidence','eligibility','live_status','parent_source','eligibility_restrictions','rolling_deadline_evidence','document_status','application_constraints']
        header+=['review_reasons','deadline_context','application_excerpt','salary_policy_url','time_warning','freshness_status','publication_date','freshness_evidence']
        ranked=[];shortlist=[]
        for (n,u),x in latest.items():
            score=x['compatibility_score']
            deadline=x['deadline']
            funding=x['funding_status']
            documented=[k for k,v in x['application_document_mentions'].items() if v]
            parent=x.get('project_source_parent','')
            parent_current=not parent or (all((n,parent,u,p) in live_edges for p in (1,2,3)) and visits_by.get((n,parent,3))=='ok' and (n,parent) in current_bodies and not CLOSED.search(current_bodies[n,parent]))
            why=review_reasons(x,good.get((n,u),False),parent_current,str(datetime.datetime.now(datetime.timezone.utc).date()))
            if not complete:why.append('partial run')
            confirmed=not why
            bucket='shortlist; live page rechecked' if confirmed else 'manual review' if score>=60 else 'lower score review'
            live=x['live_status'] if good.get((n,u),False) and parent_current else 'latest advertisement or parent check failed or rejected'
            row=[n,u,bucket,score,deadline,funding,x['title'],x['last_checked'],x['verification_pass'],','.join(map(str,x['successful_advertisement_passes'])),'; '.join(documented),' | '.join(x['deadline_evidence']),' | '.join(x['funding_evidence']),x['eligibility'],live,x.get('project_source_parent',''),' | '.join(x.get('eligibility_restrictions',[])),' | '.join(x.get('rolling_deadline_evidence',[])),x.get('document_status',''),' | '.join(x.get('application_constraints',[]))]
            row.extend([' | '.join(why),x.get('deadline_context',''),x.get('application_section',''),x.get('salary_reference',''),x.get('time_warning',''),x.get('freshness_status',''),x.get('publication_date',''),x.get('freshness_evidence','')])
            ranked.append(row)
            if confirmed: shortlist.append(row)
        ranked,duplicate_rows=merge_duplicates(ranked,latest,evidence_bodies)
        write_csv('duplicate_aliases',['institution','retained_url','alternate_url','evidence'],duplicate_rows)
        # Preserve daily history when the preferred official URL switches.
        # A partial run never changes the history baseline.
        if complete:
            for n,u,v,reason in duplicate_rows:
                old=stable_key(v); new=stable_key(u)
                if old==new:continue
                if not c.execute('SELECT 1 FROM v21_history WHERE identity=?',(new,)).fetchone():
                    c.execute('UPDATE v21_history SET identity=?,url=? WHERE identity=?',(new,u,old))
                else:
                    # Only remove the redundant history identity, not stored visit or assessment data.
                    c.execute('DELETE FROM v21_history WHERE identity=?',(old,))
        write_csv('linked_application_evidence',['institution','advertisement','guide_url','pass1','pass2','pass3','evidence','status'],(
          (n,parent,g,*(visits_by.get((n,g,p),'not_attempted') for p in (1,2,3)),
           ' | '.join(evidence(r'funding|tuition|stipend|application deadline|transcripts?|diploma|curriculum vitae|motivation letter|reference letter',guide_bodies.get((n,g),''))),
           'supporting guidance only; verify applicability to the specific vacancy')
          for (n,g),parents in guide_links.items() for parent in parents
          if (n,parent) in latest and latest[n,parent]['compatibility_score']>=50))
        shortlist=[row for row in ranked if row[2]=='shortlist; live page rechecked']
        write_csv('ranked_review',header,sorted(ranked,key=lambda x:(-x[3],x[0],x[1])))
        write_csv('shortlist',header,sorted(shortlist,key=lambda x:(-x[3],x[4],x[0])))
        write_csv('archive_status',['institution','url','reason','last_checked'],((n,u,reason,checked) for (n,u),(reason,checked) in sorted(archived.items())))
        write_csv('freshness_review',header,sorted((row for row in ranked if row[3]>=50 and (row[25].startswith(('stale posting','likely historical')) or row[4]=='unknown')),key=lambda row:(-row[3],row[0])))
        write_csv('near_threshold',header,sorted((row for row in ranked if 50<=row[3]<60),key=lambda x:(-x[3],x[4],x[0])))
        changes=collect_changes(c,run,ranked,today,closed,complete,active)
        write_csv('daily_changes',['status','institution','title','deadline','url','previous_seen','bucket'],changes)
        write_csv('local_language_review',['institution','url','title','score','deadline','funding','evidence','status'],((n,u,x['title'],x['compatibility_score'],x['deadline'],x['funding_status'],' | '.join(evidence(r'博士|奖学金|奨学金|給与|分子动力学|分子動力学|计算化学|計算化学|材料科学',evidence_bodies.get((n,u),''))),'local-language lead; CV compatibility, funding and eligibility require verification') for (n,u),x in latest.items() if n in REGIONAL_NAMES and re.search(r'[\u3400-\u9fff\u3040-\u30ff]',x['title']) and x['compatibility_score']<60))
        write_csv('application_evidence',['institution','url','document','evidence'],((n,u,doc,' | '.join(ev)) for (n,u),x in latest.items() if x['compatibility_score']>=60 for doc,ev in x['application_document_mentions'].items() if ev))
        official=defaultdict(list)
        for row in ranked:
            if topic_key(row[6]):official[topic_key(row[6])].append(row[1])
        for n,u,v,reason in duplicate_rows:
            for row in ranked:
                if row[1]==u and topic_key(row[6]):official[topic_key(row[6])].append(v)
        grouped=defaultdict(list)
        for src,link,title,*_ in source_leads:
            if src!='official link':grouped[topic_key(title) or stable_key(link)].append((src,link,title))
        write_csv('source_matches',['title','sources','links','possible_official_matches','status'],((rows[0][2],' | '.join(sorted(set(x[0] for x in rows))),' | '.join(x[1] for x in rows),' | '.join(official.get(k,[])),'possible title match only' if official.get(k) else 'official verification needed') for k,rows in grouped.items()))
        write_csv('watchlist_coverage',['name','url','last_score','title','last_known_deadline','pass1','pass2','pass3','status'],((n,u,score,t,d,visits_by.get((n,u,1),'not_attempted'),visits_by.get((n,u,2),'not_attempted'),visits_by.get((n,u,3),'not_attempted'),'three successful advertisement checks' if good.get((n,u),False) and valid_passes[n,u]=={1,2,3} else 'not verified in all passes') for n,u,score,t,d in c.execute('SELECT name,url,score,title,deadline FROM v17_watch')))
        write_csv('linked_documents',['institution','document_url','pass','parent_url','status'],document_rows)
        sql_csv('document_inventory','SELECT name,parent,child,kind,label,last_seen FROM v17_links')
        # Coverage is explicitly at institution and identified department level.
        counts=defaultdict(int)
        for (n,u,p),st in visits_by.items():
            if st=='ok':counts[n,p]+=1
        inv=defaultdict(list)
        for n,u,t,sn in c.execute('SELECT name,url,title,snippet FROM v5_inventory'):
            if n in REGISTRY:inv[n].append((u,t or '',sn or ''))
        dept=[]; field_detail=[]
        registered=defaultdict(set); registry_rows=[]
        for n,f,u,origin,last in c.execute('SELECT * FROM v22_departments'):
            if clean_department(u):registered[n,f].add(u)
            registry_rows.append((n,f,u,origin,last,*(visits_by.get((n,u,p),'not_attempted') for p in (1,2,3))))
        write_csv('department_registry',['institution','field','url','origin','last_success_run','pass1','pass2','pass3'],registry_rows)
        for n in names:
            byfield=defaultdict(set)
            for u,t,sn in inv[n]:
                if not clean_department(u,t) or NOISE.search(u+' '+t) or url_class(u,t,sn)!='department_or_group':continue
                for field in dept_fields(u,t):byfield[field].add(u)
            for field in DEPT_PATTERNS:
                urls=byfield[field]|registered[n,field]
                passed=[{u for u in urls if visits_by.get((n,u,p))=='ok'} for p in (1,2,3)]
                seen=set.union(*passed)
                dept.append((n,field,len(urls),len(seen),'identified links fetched; completeness unknown' if seen else 'identified but not retrieved' if urls else 'department not discovered; existence not established'))
                field_detail.append((n,field,*map(len,passed),len(set.intersection(*passed)),min(seen,default='')))
        write_csv('directory_coverage',['institution','url','pass1','pass2','pass3'],((n,u,*(visits_by.get((n,u,p),'not_attempted') for p in (1,2,3))) for n in names for u,t,sn in inv[n] if directory_candidate(u,t)))
        write_csv('department_gaps',['institution','field','state'],((n,f,'outside configured limit' if n not in active else status) for n,f,known,reached,status in dept))
        write_csv('department_passes',['institution','field','pass1_ok','pass2_ok','pass3_ok','same_urls_all_three','example_url'],field_detail)
        write_csv('department_coverage',['institution','department','identified_urls','successful_urls','status'],dept)
        write_csv('institutions',['name','run','inventory_urls','pass1_ok','pass2_ok','pass3_ok','status'],((n,run,len(inv[n]),counts[n,1],counts[n,2],counts[n,3], 'all three passes retrieved pages; completeness unknown' if all(counts[n,p]>0 for p in (1,2,3)) else 'partial or no retrieval' if n in active else 'outside configured limit') for n in names))
        write_csv('regional_coverage',['region','registered_institutions','all_three_passes','any_success','verified_shortlist'],((region,len(orgs),sum(all(counts[n,p]>0 for p in (1,2,3)) for n in orgs),sum(any(counts[n,p]>0 for p in (1,2,3)) for n in orgs),sum(row[0] in orgs for row in shortlist)) for region,orgs in [('Europe',[n for n in names if n not in REGIONAL_NAMES])]+[(r,[n for n in names if n in REGIONAL_ROOTS and REGIONAL_ROOTS[n][0]==r]) for r in ('Japan','China','Australia','New Zealand')]))
        render_report(out/'daily_report.html',run,ranked,changes,active,counts,dept,source_coverage,source_leads,complete)
        # Keep the original data and application evidence, but publish a single
        # sorted positions table. Unverified candidates stay visibly separate.
        changes_by_url={(n,u):state for state,n,t,d,u,old,b in changes}
        position_fields=['run_utc','run_status','record_type','change_status','region']+header
        matched=[r for r in ranked if r[3]>=60]
        matched.sort(key=lambda r:(not r[2].startswith('shortlist'),r[4]=='unknown',r[4],-r[3],r[0],r[1]))
        outcome='complete' if complete else 'partial; no verified shortlist'
        position_path=out/'positions.csv'
        def safe_cell(v):
            return "'"+v if isinstance(v,str) and v.lstrip().startswith(('=','+','-','@')) else v
        with position_path.open('w',newline='',encoding='utf-8-sig') as f:
            w=csv.writer(f);w.writerow(position_fields)
            for row in matched:
                n,u=row[:2]
                region=REGIONAL_ROOTS[n][0] if n in REGIONAL_ROOTS else 'Europe'
                w.writerow(tuple(safe_cell(v) for v in [run,outcome,'vacancy',changes_by_url.get((n,u),'not classified'),region]+row))
            if not matched:
                # A summary row is deliberately not a vacancy; an empty search
                # does not mean there are no positions on inaccessible websites.
                w.writerow([run,outcome,'run_summary','No matches at 60% or higher in this run','']+['']*len(header))
        visits_status=defaultdict(int)
        for (_,_,phase),status in visits_by.items():visits_status[status]+=1
        by_source={}
        for n in SOURCE_SEEDS:
            rows=[row for row in source_coverage if row[0]==n]
            by_source[n]={'attempted':sum(r[3]!='not_attempted' for r in rows),
                          'successful':sum(r[3]=='ok' for r in rows),
                          'not_attempted':sum(r[3]=='not_attempted' for r in rows),
                          'unverified_leads':sum(r[0]==n for r in source_leads)}
        active_depts=[r for r in dept if r[0] in active]
        summary={'version':'V24-public','run_utc':run,'run_status':outcome,
                 'positions_at_least_60':len(matched),'verified_shortlist':len(shortlist),
                 'manual_review':len(matched)-len(shortlist),
                 'configured_institutions':len(names),'active_institutions':len(active),
                 'institutions_reached_all_three':sum(all(counts[n,p]>0 for p in (1,2,3)) for n in active),
                 'active_department_combinations':len(active_depts),
                 'department_combinations_reached':sum(r[3]>0 for r in active_depts),
                 'visit_status_counts':dict(visits_status),'source_summary':by_source,
                 'passes':[dict(zip(('run','phase','planned_institutions','recorded_visits','successful_visits','unattempted_planned','status'),r)) for r in passes_finished],
                 'coverage_note':'A retrieved page does not prove exhaustive vacancy or departmental coverage. Unverified leads are not confirmed funding or availability.',
                 'details':'All original technical reports and evidence are included as CSV/HTML entries in this ZIP. The workflow adds the crawl log when encrypting.'}
        (out/'run_summary.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2),encoding='utf-8')
        # Compress raw reports only once. The original reports remain available
        # to technical reviewers without requiring dozens of individual uploads.
        with tempfile.TemporaryDirectory(dir=final_dir) as publish:
            publish=Path(publish)
            with zipfile.ZipFile(publish/'troubleshooting.zip','w',zipfile.ZIP_DEFLATED,compresslevel=6) as z:
                z.write(out/'run_summary.json','run_summary.json')
                for file in sorted(out.iterdir()):
                    if file.name not in ('positions.csv','run_summary.json') and file.is_file():
                        z.write(file,'details/'+file.name)
            (publish/'positions.csv').write_bytes(position_path.read_bytes())
            os.replace(publish/'troubleshooting.zip',final_dir/'troubleshooting.zip')
            os.replace(publish/'positions.csv',final_dir/'positions.csv')

    def build_queue(phase,wave=0):
        groups=defaultdict(list); fields_by=defaultdict(list); directories=defaultdict(list)
        monitored=watch_rows()
        department_urls=defaultdict(set); candidates=defaultdict(list)
        for n,f,u,origin,last in c.execute('SELECT name,field,url,origin,last_success FROM v22_departments'):
            if not clean_department(u):continue
            department_urls[n,u].add(f)
            if n in active and (n,u,phase) not in visits_by:
                candidates[n,f].append((0 if RECRUIT.search(u) else 1,0 if last else 1, len(urlsplit(u).path.split('/')),len(u),u))
        # Reserve at most two priority entry points per field. A growing
        # registry must not displace individual vacancies from the queue.
        dept_priority={(n,x[-1]) for (n,f),items in candidates.items() for x in sorted(items)[:2]}
        live_docs={(n,u) for n,u in c.execute("SELECT name,child FROM v17_links WHERE last_seen=? AND kind='project_document'",(run,))}
        # A watched project PDF needs its live parent checked before the child.
        parents={(n,p) for n,p,u in c.execute("SELECT name,parent,child FROM v17_links WHERE kind='project_document'") if (n,u) in monitored or (n,u) in live_docs}
        rows=c.execute('SELECT i.name,i.url,i.title,i.snippet,s.stamp,s.status FROM v5_inventory i LEFT JOIN v10_state s ON i.name=s.name AND i.url=s.url').fetchall()
        for n,u,t,sn,stamp,status in rows:
            if n not in active or (n,u,phase) in visits_by:continue
            if not canonical(u) or not allowed_host(n,urlsplit(u).hostname,REGISTRY[n]):continue
            t=t or ''
            if (n,u) in archived and u not in roots[n] and (datetime.date.fromisoformat(today)-datetime.date.fromisoformat(archived[n,u][1][:10])).days<7 and (n,u) not in fresh_links:continue
            kind=url_class(u,t,sn); text=t+' '+u
            if directory_candidate(u,t):directories[n].append((0 if status=='ok' else 1, len(urlsplit(u).path.split('/')),stamp or '',u))
            if kind=='deferred' and source_link_kind(n,u,t)=='advertisement' and not NOISE.search(text):kind='vacancy'
            fields=set(dept_fields(u,t))|department_urls.get((n,u),set())
            if (n,u) in parents:priority=0
            elif (n,u) in monitored or ((n,u) in latest and latest[n,u]['compatibility_score']>=60):priority=1
            elif (n,u) in live_docs or (n,u) in highlighted:priority=2
            elif (n,u) in fresh_links:priority=4
            elif kind=='department_directory':priority=5
            elif u in directory_hits[n] and clean_department(u,t):priority=5
            elif u in roots[n] or (n,u) in dept_priority:priority=3
            elif (n,u) in latest and latest[n,u]['compatibility_score']>=50:priority=4
            elif kind in ('archive','deferred') and not regional_project_path(u) or NOISE.search(text) and not JOBTITLE.search(t or ''):continue
            else:
                priorities={1:{'portal':6,'vacancy':5,'department_or_group':5,'homepage':3},2:{'department_or_group':5,'vacancy':4,'portal':6,'homepage':3},3:{'vacancy':4,'department_or_group':5,'portal':6,'homepage':3}}
                priority=4 if regional_project_path(u) else priorities[phase].get(kind,7)
                if stamp and status in ('blocked','redirect_external','unsupported') and not RECRUIT.search(text) and kind!='department_or_group':continue
            scientific=0 if TOPIC.search(text) or re.search(r'nanocrystal|nanoparticle|soft.matter|simulation|computational|coarse.grain|colloid',text,re.I) else 1
            score=(priority,scientific,0 if RECRUIT.search(text) else 1,0 if fields else 1,1 if status in ('blocked','error','redirect_external') else 0,stamp or '',u)
            groups[n].append(score)
            if (kind=='department_or_group' or (n,u) in department_urls) and clean_department(u,t) and not NOISE.search(text):
                for f in fields:fields_by[n,f].append(dept_rank(u,t,stamp,status))
        cap=max(10,int(os.getenv('URL_CAP_PER_PHASE','65')))
        queues={}
        for n,items in groups.items():
            remaining=max(0,cap-phase_counts[n,phase])
            if wave==0:remaining=min(remaining,max(10,(cap*2)//3))
            if not remaining:continue
            ordered=sorted(set(items))
            chosen=[]; used=set()
            def pick(u):
                if u not in used and len(chosen)<remaining:
                    chosen.append(u);used.add(u)
            # Priority watch/parent and entry portals (bounded by cap).
            # Reserve at least six places where possible for actual department links.
            reserve=min(10,remaining//2)
            for x in ordered:
                if x[0]>3 or len(chosen)>=remaining-reserve:break
                pick(x[-1])
            # Round-robin discipline reservation: one previously unvisited
            # department or group entry per identified field before bulk jobs.
            # Rotate field order so a small smoke-test cap is not biased.
            fields=list(DEPT_PATTERNS)
            shift=(phase-1)*2%len(fields); fields=fields[shift:]+fields[:shift]
            for f in fields:
                for x in sorted(fields_by.get((n,f),[])):
                    if x[-1] not in used:
                        pick(x[-1]);break
            # Dedicated breadth reserve; directory links discovered in this run
            # can introduce whole departments even when none were previously known.
            for x in sorted(directories[n])[:3]:pick(x[-1])
            # Reserve fresh official ads before advancing through older inventory.
            for x in [a for a in ordered if (n,a[-1]) in fresh_links][:max(2,remaining//5)]:pick(x[-1])
            for x in ordered:pick(x[-1])
            if chosen:queues[n]=deque(chosen)
        result=[]
        ordered=[n for n in names if n in queues]
        if ordered:
            offset=(datetime.date.today().toordinal()+phase*31)%len(ordered)
            ordered=ordered[offset:]+ordered[:offset]
        while queues:
            for n in ordered:
                if n in queues:
                    result.append((n,queues[n].popleft()))
                    if not queues[n]:del queues[n]
        return result

    def execute_phase(phase,end):
        workers=max(1,min(32,int(os.getenv('CRAWL_WORKERS','24'))))
        maxwaves=max(1,int(os.getenv('CRAWL_WAVES','4')))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for wave in range(maxwaves):
                if time.monotonic()>=end:break
                queue=build_queue(phase,wave)
                if not queue:break
                c.executemany('INSERT OR IGNORE INTO v10_plan VALUES (?,?,?,?)',((run,phase,n,u) for n,u in queue));c.commit()
                planned=set(queue)
                deps=defaultdict(set)
                for n,parent,child in c.execute("SELECT name,parent,child FROM v17_links WHERE kind='project_document'"):
                    if (n,parent) in planned and (n,child) in planned and parent!=child:deps[n,child].add((n,parent))
                deferred=[]
                for result in dispatch_by_host(pool,queue,workers,end,retries,phase,watch_rows()):
                    key=result[:2]
                    if any((n,u,phase) not in visits_by for n,u in deps[key]):deferred.append(result)
                    else:record(phase,result)
                for result in deferred:record(phase,result)
        for n in active:
            hits=sum(st=='ok' for (name,u,p),st in visits_by.items() if name==n and p==phase)
            log_discovery(n,'ok' if hits else 'not_completed',f'direct_pass_{phase}: {hits} successful pages')
        c.commit()
    start=time.monotonic()
    span=max(0,STOP-start-180)
    def import_sources(rows):
        safe=list(clean_rows(rows))
        add_rows(safe)
        highlighted.update((n,u) for n,u,_,_ in safe if n in active)
    passes_finished=[]
    for phase in (1,2,3):
        end=start+span*phase/3
        if full_run and time.monotonic()+60<end:
            audit,hints=source_discovery(min(end-45,time.monotonic()+360),import_sources)
            source_coverage.extend(tuple(row)+(phase,) for row in audit)
            source_leads=unique_leads(source_leads+hints)
        else:
            source_coverage.extend((n,us[0],'','not_attempted','smoke test or runtime budget',0,0,phase) for n,us in SOURCE_SEEDS.items())
        c.commit()
        execute_phase(phase,end)
        ok_count=sum(p==phase and st=='ok' for (_,_,p),st in visits_by.items())
        planned_missing=c.execute('SELECT COUNT(*) FROM v10_plan p WHERE run=? AND phase=? AND NOT EXISTS (SELECT 1 FROM visits v WHERE v.run=p.run AND v.name=p.name AND v.url=p.url AND v.pass=p.phase)',(run,phase)).fetchone()[0]
        truncated=bool(planned_missing or time.monotonic()>=end or not ok_count)
        passes_finished.append((run,phase,len(active),sum(p==phase for _,_,p in visits_by),ok_count,planned_missing,'partial' if truncated else 'finished'))
        write_csv('progress',['run','phase','planned_institutions','recorded_visits','successful_visits','unattempted_planned','status'],passes_finished)
    report(complete=all(row[-1]=='finished' for row in passes_finished))
    c.close()
    staging.cleanup()
    print('V24-public finished. See reports/positions.csv and reports/troubleshooting.zip. Coverage is bounded, not exhaustive.',flush=True)

if __name__=='__main__':
    main()
