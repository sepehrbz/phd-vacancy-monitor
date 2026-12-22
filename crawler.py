"""V18-public: persistent watchlist, linked project evidence, iterative three-pass institutional crawl."""
import json
import hashlib
import csv, os, re, sqlite3, time, datetime, requests
from pathlib import Path
from urllib.parse import urlsplit, urlunsplit, parse_qsl, urlencode
from collections import defaultdict, deque
from concurrent.futures import ThreadPoolExecutor
from bs4 import BeautifulSoup
import urllib.robotparser
from functools import lru_cache
import threading
import subprocess
from urllib.parse import urljoin
from email.utils import parsedate_to_datetime
API = 'https://api.firecrawl.dev/v2/search'
KEY = ''  # Public free edition: external paid API disabled.
UA = 'AcademicVacancyResearchBot/18.0'
SCRAPE_LIMIT = 0
SCRAPES = 0
SCRAPE_CACHE = {}
SCRAPE_LOCK = threading.Lock()
STOP = time.monotonic() + int(os.getenv('CRAWL_SECONDS', '18000'))
TOPIC = re.compile('molecular dynamics|atomistic|molecular simulat|computational chem|nanofluid|interfacial water|machine.learning potential|free.energy|computational materials|electronic structure|molecular model', re.I)
PHD = re.compile('\\bphd\\b|doctoral|doctorat|doktorand|promovendus', re.I)
OPEN = re.compile('apply|application|deadline|closing date|bewerbung|vacanc|position|recruit', re.I)
FUND = re.compile('salary|stipend|funded|scholarship|studentship|employment contract|doctoral contract', re.I)
LOCK = threading.Lock()
HOSTS = {}

def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()
API_LOCK = threading.Lock()
API_LAST = 0.0
API_CALLS = 0
API_MAX = 0
API_DISABLED = ''
API_INTERVAL = float(os.getenv('API_INTERVAL', '10'))

def api_post(url, payload):
    global API_LAST, API_CALLS, API_DISABLED
    with API_LOCK:
        if API_DISABLED:
            raise RuntimeError(API_DISABLED)
        for attempt in range(3):
            wait = max(0, API_INTERVAL - (time.monotonic() - API_LAST))
            if API_CALLS >= API_MAX or time.monotonic() + wait + 45 >= STOP:
                raise RuntimeError('API request or runtime budget exhausted')
            time.sleep(wait)
            API_CALLS += 1
            API_LAST = time.monotonic()
            r = requests.post(url, headers={'Authorization': 'Bearer ' + KEY, 'Content-Type': 'application/json'}, json=payload, timeout=(5, 40))
            if r.status_code in (401, 402, 403):
                API_DISABLED = 'Firecrawl disabled for this run: HTTP ' + str(r.status_code)
                raise RuntimeError(API_DISABLED)
            if r.status_code != 429:
                r.raise_for_status()
                return r
            delay = 30 * 2 ** attempt
            try:
                delay = max(delay, float(r.headers.get('Retry-After', '0')))
            except ValueError:
                try:
                    delay = max(delay, (parsedate_to_datetime(r.headers['Retry-After']) - datetime.datetime.now(datetime.timezone.utc)).total_seconds())
                except Exception:
                    pass
            print('API rate limited; retry delay', delay, flush=True)
            if attempt == 2 or time.monotonic() + delay + 45 >= STOP:
                r.raise_for_status()
            time.sleep(delay)
LINKS = {}
LINK_LOCK = threading.Lock()
RELEVANT = re.compile('phd|doctoral|doctorat|doktor|vacanc|career|jobs|recruit|stellen|emploi|positions|pagination|next page|research group|department|faculty|school|chemistry|physics|materials|biology|biotech|chemical engineering|laborator|wissenschaft|recherche|stellenangebot|vacature|ledig', re.I)

def discover(seed):
    name, url, kind = seed
    domain = urlsplit(url).hostname.removeprefix('www.')
    terms = {'group': 'research group lab open PhD positions molecular dynamics computational chemistry nanomaterials simulation', 'department': 'department chemistry physics chemical engineering materials science biology biotechnology doctoral vacancies PhD openings', 'portal': 'official doctoral PhD jobs vacancies recruitment open positions chemistry physics materials'}
    query = f'site:{domain} {terms[kind]}'
    if not KEY or API_DISABLED or API_CALLS >= API_MAX:
        return (name, 'not_attempted', kind + ': ' + (API_DISABLED or 'missing API key or API budget exhausted'), [])
    try:
        r = api_post(API, {'query': query, 'limit': 10, 'sources': ['web']})
        r.raise_for_status()
        j = r.json()
        if not j.get('success'):
            raise ValueError('API returned unsuccessful result')
        rows = j.get('data', {}).get('web', [])
        found = []
        for x in rows:
            u = x.get('url', '')
            h = urlsplit(u).hostname or ''
            if urlsplit(u).scheme == 'https' and allowed_host(name,h,domain):
                found.append((name, u, x.get('title', ''), x.get('description', '')))
        return (name, 'ok', kind + ': ' + str(len(found)), found)
    except Exception as e:
        return (name, 'error', kind + ': ' + type(e).__name__ + ' ' + str(e)[:250], [])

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

def canonical(url):
    try: p = urlsplit(url)
    except (ValueError,TypeError): return None
    if p.scheme != 'https' or not p.hostname or p.username or p.password:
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
            if 'JobPosting' in ([t] if isinstance(t, str) else t):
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
                rp = robots(origin)
                if rp is None or not rp.can_fetch(UA, current):
                    return (name, url, stamp, 'blocked', 'robots unavailable/disallowed: ' + current, '')
                r = requests.get(current, headers={'User-Agent': UA}, timeout=(5, 12), allow_redirects=False)
                time.sleep(1)
            if r.is_redirect:
                dest = urljoin(current, r.headers['Location'])
                if urlsplit(dest).scheme != 'https' or not allowed_host(name,urlsplit(dest).hostname,urlsplit(url).hostname):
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
            if 'html' not in r.headers.get('Content-Type', '').lower():
                return (name, url, stamp, 'unsupported', r.headers.get('Content-Type', ''), '')
            soup = BeautifulSoup(r.text, 'html.parser')
            heading = soup.select_one('main h1, article h1, h1')
            actual_title = heading.get_text(' ', strip=True) if heading else ''
            discovered = []
            for a in soup.select('a[href]'):
                dest = urljoin(current, a['href']).split('#')[0]
                dp = urlsplit(dest)
                label = a.get_text(' ', strip=True)
                if dp.scheme == 'https' and dp.hostname and allowed_host(name,dp.hostname,urlsplit(url).hostname) and (dest != current) and (RELEVANT.search(label + ' ' + dp.path) or listing_link_kind(dest,label) or support_kind(dest,label)) and (not re.search('\\.(jpg|png|zip|docx|mp4)$', dp.path, re.I)):
                    discovered.append((name, dest, label, ''))
            body = 'TITLE: ' + actual_title + '\n' + isolate_text(soup)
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
    global SCRAPES
    result = direct_fetch(item)
    name, url, stamp, status, detail, body = result
    if not KEY or API_DISABLED or API_CALLS >= API_MAX or status != 'thin_content' or '403' in detail or ('401' in detail) or ('429' in detail):
        return result
    if time.monotonic() >= STOP:
        return result
    with SCRAPE_LOCK:
        if url in SCRAPE_CACHE:
            return result[:-2] + (detail + '; fallback already attempted in this run', '')
        if SCRAPES >= SCRAPE_LIMIT:
            return result[:-2] + (detail + '; fallback budget exhausted', '')
        SCRAPES += 1
        SCRAPE_CACHE[url] = True
    try:
        r = api_post('https://api.firecrawl.dev/v2/scrape', {'url': url, 'formats': ['markdown'], 'onlyMainContent': True})
        r.raise_for_status()
        j = r.json()
        data = j.get('data', {})
        body = data.get('markdown', '')
        final = data.get('metadata', {}).get('sourceURL', url)
        if not allowed_host(name,urlsplit(final).hostname,urlsplit(url).hostname):
            return result[:-2] + (detail + '; fallback redirected to different host', '')
        if j.get('success') and len(body.strip()) >= 150:
            return (name, url, stamp, 'ok', 'Firecrawl scrape fallback; ' + detail, body)
        return result[:-2] + (detail + '; fallback insufficient', '')
    except Exception as e:
        return result[:-2] + (detail + '; fallback ' + type(e).__name__, '')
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
 'nov':11,'november':11,'novembre':11,'dec':12,'dez':12,'december':12,'dezember':12,'décembre':12,'decembre':12}
DATE_TOKEN = re.compile(r'(?<!\d)(?:20\d{2}-\d{2}-\d{2}|\d{1,2}[./-]\d{1,2}[./-]20\d{2}|\d{1,2}(?:st|nd|rd|th)?[. ]+[^\W\d_]+[., ]+20\d{2}|[^\W\d_]+[. ]+\d{1,2}(?:st|nd|rd|th)?[,]? +20\d{2})(?!\d)',re.I)
DEADLINE_LABEL = re.compile(r'application\s+(?:deadline|closes?|closing date|end date)|last(?: date for)? application date|last date to apply|closing date|submission is possible until|apply (?:for (?:this|the) (?:position|vacancy) )?(?:no later than|at least until|on or before|before|by|until)|applications? (?:must be (?:received|submitted) (?:by|before)|close[sd]? (?:on|at)?|(?:are )?accepted until)|deadline(?: for applications)?|solliciteer uiterlijk|uiterste sollicitatiedatum|solliciteren tot|bewerbungsfrist|bewerbungsschluss|date limite(?: de candidature)?|clôture des candidatures',re.I)
CLOSED = re.compile(r'applications? (?:are|have been) closed|this (?:vacancy|position) (?:is|has been) (?:closed|filled)|no longer accepting applications|vacancy (?:has expired|is no longer available)|position has been filled',re.I)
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
def deadline_details(body):
    text=' '.join(body.split())
    # Archived English-language PDF ads sometimes put a clock between day and year.
    text=re.sub(r'(\d{1,2}),?\s+\d{1,2}[.:]\d{2}\s*(?:am|pm)\s+(20\d{2})',r'\1 \2',text,flags=re.I)
    dates={}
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
    text = ' '.join(body.split())
    heading = body.split('\n',1)[0].removeprefix('TITLE: ').strip() if body.startswith('TITLE: ') else title
    # Restrict topic and methods to the research section when recognizable.
    research = re.split(r'\b(?:job requirements|what we ask of you|what we offer|this is what we offer you|your profile|application procedure)\b',text, maxsplit=1,flags=re.I)[0]
    scores = {}
    for category,(weight,rules) in RULES.items():
        scope = research if category in ('topic','methods','experience') else text
        hits = [(points,evidence(pattern,scope)) for points,pattern in rules]
        points, snippets = next(((points,ev) for points,ev in hits if ev),(0,[]))
        scores[category] = {'points':points,'maximum':weight,'evidence':snippets}
    # AI development is not equivalent to applying molecular simulation.
    if re.search(r'\bAI for Science\b|protein engineering',heading,re.I):
        scores['topic']['points'] = min(12,scores['topic']['points'])
    gaps = evidence(r'(?:demonstrable background in machine learning|expertise in (?:the development of )?deep learning|density functional theory|\bDFT\b|ab initio|PyTorch|TensorFlow|topological data analysis)',text)
    docs = {}
    doc_section=re.search(r'(?:following documents|documents to your application|application (?:procedure|documents|package)|application should include|application must include|how to apply|to apply)[\s:]+',text,re.I)
    shared_marker=text.find('Shared programme application requirements:')
    doc_scope=text[shared_marker:shared_marker+4500] if shared_marker>=0 else text[doc_section.start():doc_section.start()+3500] if doc_section else text
    for label,pattern in {'CV':r'curriculum vitae|\bCV\b|résumé|narrative CV','cover letter':r'cover letter|motivation letter','transcripts':r'transcripts?|academic records','diploma':r'diplomas?|degree certificates?','references':r'referees|references?|recommendation letters?','language certificate':r'IELTS|TOEFL|language certificate|English (?:B2|proficiency)','publication list':r'publication list|list of publications','mobility declaration':r'mobility declaration|mobility form|proof of (?:address|residence)|mobility rule compliance','research proposal':r'research proposal|project idea|research statement|understanding of the research project|short essay','writing sample':r'writing sample|sample of (?:your )?(?:original )?scientific writing|thesis abstract|abstract of your MSc thesis|representative publication'}.items():
        docs[label] = evidence(pattern,doc_scope)
    funding = evidence(r'fully funded|gross monthly salary|employment contract|stipend|scholarship|100\s*%\s*employment|full.time employment|salary of|gross per month|salary range|baseSalary|tuition fees',text)
    negative = evidence(r'not (?:fully )?funded|self.funded|unfunded|funding is not guaranteed|subject to funding|must secure (?:your own )?funding|home fees only|international fee difference',text)
    explicit = bool(re.search(r'\bfully funded\b',text,re.I))
    employed = bool(re.search(r'100\s*%\s*employment|full.time (?:employment|position|contract)|employment contract|fixed.term contract',text,re.I))
    pay = bool(re.search(r'salary|gross per month|baseSalary|remuneration|stipend',text,re.I))
    duration = bool(re.search(r'\bduration\s*[:–-]?\s*(?:36|42|48)\s*months\b|(?:position|contract|employment|funding|studentship|offer|appointment).{0,110}\b(?:four|three|4|3)[ -]years?\b|\b(?:four|three|4|3)[ -]years?\b.{0,80}(?:position|contract|employment|funding|studentship|appointment)|(?:position|contract|employment|funding|studentship).{0,90}\b(?:36|42|48) months\b|one year.{0,100}another three years',text,re.I))
    salaried = employed and duration and pay
    employment = employed and duration
    status = 'conflicting or conditional funding' if negative else 'explicit fully funded wording' if explicit else 'salaried doctoral contract with duration' if salaried else 'full-time multi-year employment; salary unspecified' if employment else 'unknown; manual verification'
    old = re.search(r'/uploads/(\d{4})/',url)
    historical = bool(old and int(old[1]) < datetime.datetime.now(datetime.timezone.utc).year-1)
    score = sum(v['points'] for v in scores.values())
    bucket = 'archive review' if historical else 'priority review' if score >= 60 and (explicit or salaried) and not negative and candidate[0] != 'unknown' and ';' not in candidate[0] else 'uncertain review' if score >= 60 else 'lower score review'
    return {'title':heading,'deadline':candidate[0],'deadline_evidence':deadline_details(body)[1],'funding_evidence':funding,'funding_status':status,'funding_caveats':negative,'duration_evidence':evidence(r'\b(?:four|three|4|3)[ -]years?\b|\b\d+ months\b',text),'eligibility':'not verified','eligibility_evidence':evidence(r'master.s degree|\bMSc\b|eligible|English proficiency|nationality|residency',text),'historical_url_flag':historical,'compatibility_score':score,'categories':scores,'possible_skill_gaps':gaps,'application_document_mentions':docs,'document_status':'mentions in application section' if doc_section else 'mentions only; requirements uncertain','application_constraints':evidence(r'maximum|at most|single PDF|one A4|page limit|mandatory|optional|combined into',text),'review_bucket':bucket,'status':'heuristic assessment; all leads require verification'}

# V10: conservative recruitment triage; deferred URLs remain in inventory.
def url_class(url, title='', snippet=''):
    title, snippet = title or '', snippet or ''
    path = urlsplit(url).path.lower()
    text = title + ' ' + path
    if snippet == 'seed': return 'homepage'
    if re.search(r'career.design.lab|career.guidance|training.program|trainingprogramme|student.profile|student.services|mailman|pipermail|mailing.list|student.organizations|wellbeing|well-being|mentoring', text, re.I) and not ROLE.search(title): return 'deferred'
    if re.search(r'/(?:19\d{2}|20[01]\d|202[0-3])/(?:0?[1-9]|1[0-2])(?:/|$)',path) and not ROLE.search(title): return 'archive'
    if re.search(r'\bpostdoc(?:toral)?\b|associate professor|senior researcher', title, re.I) and not ROLE.search(title): return 'deferred'
    if re.search(r'/uploads/(20\d{2})/', path) and path.endswith('.pdf'):
        year = int(re.search(r'/uploads/(20\d{2})/', path)[1])
        if year < datetime.datetime.now(datetime.timezone.utc).year - 1: return 'archive'
    if re.search(r'/news/|/newsroom/|/events/|/people/|training.program|doctoral.student.courses|course.book',text,re.I): return 'deferred'
    if ROLE.search(title) or re.search(r'phd[-_](?:position|student|candidate|vacanc)|doctoral[-_](?:position|candidate)|/job/view/|/vacancies/[^/]+', path): return 'vacancy'
    if re.search(r'course.book|candidacy.exam|annual.report|training.offer|for.phd.students|/news/|/newsroom/|/people/|/portalfiles/|/thesis', text, re.I): return 'deferred'
    if re.search(r'vacanc|career|/jobs|recruit|stellen|emploi|open.position|job.offer', text, re.I): return 'portal'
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
    return bool(re.search(r'\b(?:ph\.?d\.?|doctoral|doctorat|doktorand|promovendus|doktorandienst)\b', text, re.I) and not re.search(r'\bpost[ -]?doc(?:toral)?\b',text,re.I))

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
JOBTITLE=re.compile(r'\b(?:ph\.?d\.?|doctoral|doctorat|doktorand\w*|promovendus)\s+(?:positions?|researchers?|candidates?|fellows?|studentships?|students?|projects?|scholarship holders?)\b|\b(?:positions?|vacancies|studentships?)\b.{0,45}\b(?:phd|doctoral)\b|\b(?:phd|doctoral)\b.{0,12}\b(?:in|on|for)\b|\b(?:doktorand\w*|promovendus|doctorant\w*)\b',re.I)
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
    if NONJOB.search(heading) or re.search(r'/doctoral-education/|/new-students/|/events/|/news/|/newsroom/|/people/',path): return 'rejected','student information or listing (follow project links)'
    if re.search(r'\bpostdoc(?:toral)?\b|\bprofessor\b',heading,re.I): return 'uncertain','mixed or non-doctoral heading'
    if path.rstrip('/').endswith('/apply'): return 'duplicate','application form URL'
    if not JOBTITLE.search(heading): return 'uncertain','no explicit individual doctoral job heading'
    if not (HIRING.search(body) or d!='unknown'): return 'uncertain','no hiring evidence'
    return 'accepted','doctoral job heading and hiring wording'
EXPANSION = [('University of Oxford', 'ox.ac.uk', 'https://www.jobs.ox.ac.uk/'), ('University of Cambridge', 'cam.ac.uk', 'https://www.jobs.cam.ac.uk/'), ('Imperial College London', 'imperial.ac.uk', 'https://www.imperial.ac.uk/jobs/'), ('University College London', 'ucl.ac.uk', 'https://www.ucl.ac.uk/work-at-ucl/'), ('Technical University of Munich', 'tum.de', 'https://www.tum.de/en/about-tum/careers-and-jobs'), ('LMU Munich', 'lmu.de', 'https://www.lmu.de/en/about-lmu/working-at-lmu/'), ('Heidelberg University', 'uni-heidelberg.de', 'https://www.uni-heidelberg.de/en/job-market'), ('RWTH Aachen University', 'rwth-aachen.de', 'https://www.rwth-aachen.de/'), ('Karlsruhe Institute of Technology', 'kit.edu', 'https://www.pse.kit.edu/english/karriere.php'), ('University of Groningen', 'rug.nl', 'https://www.rug.nl/about-ug/work-with-us/job-opportunities/'), ('Eindhoven University of Technology', 'tue.nl', 'https://jobs.tue.nl/en/'), ('University of Twente', 'utwente.nl', 'https://www.utwente.nl/en/organisation/careers/'), ('Utrecht University', 'uu.nl', 'https://www.uu.nl/en/organisation/working-at-utrecht-university/jobs'), ('KU Leuven', 'kuleuven.be', 'https://www.kuleuven.be/personeel/jobsite/jobs'), ('Ghent University', 'ugent.be', 'https://jobs.ugent.be/'), ('Lund University', 'lu.se', 'https://www.lunduniversity.lu.se/about-university/work-lund-university'), ('KTH Royal Institute of Technology', 'kth.se', 'https://www.kth.se/en/om/work-at-kth/lediga-jobb'), ('Uppsala University', 'uu.se', 'https://www.uu.se/en/about-uu/join-us/jobs-and-vacancies'), ('University of Copenhagen', 'ku.dk', 'https://employment.ku.dk/phd/'), ('Aarhus University', 'au.dk', 'https://international.au.dk/about/profile/vacant-positions')]
EXPANSION += [('University of Manchester', 'manchester.ac.uk', 'https://www.jobs.manchester.ac.uk/'), ('University of Bristol', 'bristol.ac.uk', 'https://www.bristol.ac.uk/jobs/'), ('University of Warwick', 'warwick.ac.uk', 'https://warwick.ac.uk/services/humanresources/vacancies/'), ('University of Birmingham', 'birmingham.ac.uk', 'https://www.birmingham.ac.uk/jobs'), ('University of Leeds', 'leeds.ac.uk', 'https://jobs.leeds.ac.uk/'), ('University of Sheffield', 'sheffield.ac.uk', 'https://www.sheffield.ac.uk/jobs'), ('University of Southampton', 'soton.ac.uk', 'https://jobs.soton.ac.uk/'), ('University of Nottingham', 'nottingham.ac.uk', 'https://jobs.nottingham.ac.uk/'), ('University of Bath', 'bath.ac.uk', 'https://www.bath.ac.uk/jobs/'), ('University of York', 'york.ac.uk', 'https://jobs.york.ac.uk/'), ('University of Bonn', 'uni-bonn.de', 'https://www.uni-bonn.de/en/university/working-at-the-university'), ('TU Dresden', 'tu-dresden.de', 'https://tu-dresden.de/tu-dresden/arbeiten-an-der-tud/stellenangebote'), ('Technical University of Berlin', 'tu.berlin', 'https://www.tu.berlin/en/working-at-tu-berlin'), ('University of Hamburg', 'uni-hamburg.de', 'https://www.uni-hamburg.de/en/stellenangebote.html'), ('University of Göttingen', 'uni-goettingen.de', 'https://www.uni-goettingen.de/en/'), ('University of Basel', 'unibas.ch', 'https://jobs.unibas.ch/'), ('University of Zurich', 'uzh.ch', 'https://www.uzh.ch/en/explore/work.html'), ('University of Geneva', 'unige.ch', 'https://www.unige.ch/'), ('University of Vienna', 'univie.ac.at', 'https://jobs.univie.ac.at/'), ('TU Wien', 'tuwien.at', 'https://jobs.tuwien.ac.at/'), ('University of Oslo', 'uio.no', 'https://www.uio.no/english/about/vacancies/'), ('Norwegian University of Science and Technology', 'ntnu.edu', 'https://www.ntnu.edu/vacancies'), ('University of Bergen', 'uib.no', 'https://www.uib.no/en/about/84777/vacant-positions'), ('Stockholm University', 'su.se', 'https://www.su.se/english/about-the-university/work-at-su'), ('Linköping University', 'liu.se', 'https://liu.se/en/work-at-liu/vacancies'), ('AMOLF', 'amolf.nl', 'https://amolf.nl/jobs'), ('Forschungszentrum Jülich', 'fz-juelich.de', 'https://www.fz-juelich.de/en/careers'), ('Empa', 'empa.ch', 'https://www.empa.ch/web/empa/jobs'), ('Institute of Science and Technology Austria (ISTA)', 'ista.ac.at', 'https://ista.ac.at/en/jobs/'), ('Max Planck Institute for Polymer Research', 'mpip-mainz.mpg.de', 'https://www.mpip-mainz.mpg.de/')]
PORTAL_ROOTS.update({p:n for n,d,p in EXPANSION})

EXTERNAL = {"Institute of Chemical Research of Catalonia (ICIQ)": {"terra-med.euroregio.eu"}, "University of Twente": {"utwentecareers.nl"}, "University of Oslo": {"jobbnorge.no"}, "Norwegian University of Science and Technology": {"jobbnorge.no"}, "University of Bergen": {"jobbnorge.no"}}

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

def main():
    run=now()
    out=Path('reports'); out.mkdir(exist_ok=True)
    c=sqlite3.connect('search.sqlite')
    c.executescript("""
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
    names=list(REGISTRY)
    limit=max(1,int(os.getenv('SEARCH_LIMIT',str(len(names)))))
    active=set(names[:limit])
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
    # Copy historical alias inventory without deleting original rows.
    for old,new in ALIASES.items():
        if old!=new:
            c.execute('INSERT OR IGNORE INTO v5_inventory SELECT ?,url,title,snippet FROM v5_inventory WHERE name=?',(new,old))
    def add_rows(rows):
        safe=[]
        for n,u,t,sn in clean_rows(rows):
            if n in REGISTRY and allowed_host(n,urlsplit(u).hostname,REGISTRY[n]):
                safe.append((n,u,(t or '')[:500],(sn or '')[:1000]))
        c.executemany('INSERT OR IGNORE INTO v5_inventory VALUES (?,?,?,?)',safe)
    add_rows((n,u,'Institution homepage' if u=='https://'+REGISTRY[n]+'/' else 'Official listing seed','seed') for n,us in roots.items() for u in us)
    # Import all historical high-match advertisements, not just last run.
    # Expired dates remain in the watch report but are excluded from daily priority.
    for n,u,stamp,raw in c.execute('SELECT name,url,run,assessment FROM v8_assessments ORDER BY run').fetchall():
        try:
            a=json.loads(raw); score=int(a.get('compatibility_score',0))
            if n not in REGISTRY or score<60 or NONJOB.search(a.get('title','') or ''):continue
            u=canonical(u)
            if not u or not allowed_host(n,urlsplit(u).hostname,REGISTRY[n]):continue
            c.execute("""INSERT INTO v17_watch VALUES (?,?,?,?,?,?,?) ON CONFLICT(name,url) DO UPDATE SET score=excluded.score,title=excluded.title,deadline=excluded.deadline,last_seen=excluded.last_seen WHERE excluded.last_seen>=v17_watch.last_seen""",(n,u,score,a.get('title',''),a.get('deadline','unknown'),stamp,stamp))
        except (ValueError,TypeError,KeyError):continue
    today=str(datetime.datetime.now(datetime.timezone.utc).date())
    def watch_rows():
        return {(n,u):(score,title,d) for n,u,score,title,d in c.execute('SELECT name,url,score,title,deadline FROM v17_watch') if n in active and (not d or d=='unknown' or any(x>=today for x in d.split('; ')))}
    watched=watch_rows()
    add_rows((n,u,t,'V17 historical match') for (n,u),(_,t,_) in watched.items())
    c.commit()
    validation=[]; provenance=[]; portal_checks=[]
    identities={}; body_keys={}; latest={}; good={}; valid_passes=defaultdict(set)
    visits_by={}
    current_bodies={}; document_rows=[]; source_parent={}; phase_counts=defaultdict(int)
    def write_csv(file,header,rows):
        with open(out/(file+'.csv'),'w',newline='',encoding='utf-8') as f:
            w=csv.writer(f);w.writerow(header);w.writerows(rows)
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
        for _,dest,label,_ in clean_rows(links):
            kind=support_kind(dest,label) or listing_link_kind(dest,label)
            if kind: provenance.append((n,u,dest,label,kind))
            if kind in ('project_document','application_guide') and allowed_host(n,urlsplit(dest).hostname,REGISTRY[n]):
                c.execute('INSERT OR REPLACE INTO v17_links VALUES (?,?,?,?,?,?)',(n,u,dest,kind,label,run))
        if u in roots[n] or url_class(u)=='portal':
            portal_checks.append((n,u,u,status,detail,len(links)))
        # Every previously accepted candidate that cannot be rechecked is downgraded.
        if (n,u) in latest and status!='ok':
            good[n,u]=False
        if status!='ok':
            current_bodies.pop((n,u),None)
            c.commit();return
        # A project PDF only inherits common application information from a
        # freshly retrieved parent with a current explicit project link.
        parents=c.execute("SELECT parent,kind,label FROM v17_links WHERE name=? AND child=? AND last_seen=?",(n,u,run)).fetchall()
        project_src=''
        for par,kind,label in parents:
            if kind=='project_document' and (n,par) in current_bodies:
                parent_body=current_bodies[n,par]
                enhanced=project_body(body,parent_body)
                if enhanced and not CLOSED.search(parent_body) and PHD.search(parent_body) and (HIRING.search(parent_body) or strict_deadline(parent_body)!='unknown'):
                    project_src=par;body=enhanced;source_parent[n,u]=par;break
        if parents:
            document_rows.append((n,u,phase,project_src or parents[0][0],'project-specific evidence extracted' if project_src else 'document retrieved; not an individual project or parent not current'))
        if parents and not project_src:
            good[n,u]=False
            c.commit();return
        title_row=c.execute('SELECT title FROM v5_inventory WHERE name=? AND url=?',(n,u)).fetchone()
        title=title_row[0] if title_row else ''
        heading=body.split('\n',1)[0].removeprefix('TITLE: ').strip() if body.startswith('TITLE: ') else title
        if doctoral_heading(heading) or any(support_kind(dest,label)=='project_document' for _,dest,label,_ in links):
            current_bodies[n,u]=body[:100000]
        if not (doctoral_heading(heading) or (n,u) in latest or url_class(u,title)=='vacancy'):
            c.commit();return
        decision,reason=validate_identity(body,title,u)
        # Collective programme pages remain manual-review parents, not a single
        # high-scoring project. Individual PDF children are assessed separately.
        collective=bool(re.search(r'\b[2-9]\d*\s+(?:phd|doctoral)\s+positions|predoctoral programme',heading,re.I))
        if collective and not project_src and decision=='accepted': reason='collective call; funding and score require project-specific verification'
        key=vacancy_key(u)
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
        if x['compatibility_score']>=60:
            c.execute("INSERT INTO v17_watch VALUES (?,?,?,?,?,?,?) ON CONFLICT(name,url) DO UPDATE SET score=excluded.score,title=excluded.title,deadline=excluded.deadline,last_seen=excluded.last_seen",(n,u,x['compatibility_score'],x['title'],x['deadline'],run,run))
        x['successful_advertisement_passes']=sorted(valid_passes[n,u])
        x['live_status']='advertisement retrieved; application eligibility not confirmed'
        x['rechecked_in_pass3']=phase==3 and len(valid_passes[n,u])>=2
        latest[n,u]=x;good[n,u]=True
        c.execute('INSERT OR REPLACE INTO v8_assessments VALUES (?,?,?,?,?)',(run,n,u,json.dumps(x,ensure_ascii=False),body[:100000]))
        c.execute('INSERT OR REPLACE INTO v5_candidates VALUES (?,?,?,?,?,?)',(run,n,u,*cand))
        m=TOPIC.search(body)
        excerpt=body[max(0,m.start()-900):m.end()+1800] if m else body[:2700]
        c.execute('INSERT OR REPLACE INTO leads VALUES (?,?,?,?)',(run,n,u,excerpt))
        c.commit()
    def report():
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
        write_csv('vacancy_validation',['name','url','identity','decision','reason','phase'],validation)
        write_csv('vacancy_provenance',['institution','source_page','destination','label','kind'],provenance)
        write_csv('portal_coverage',['institution','root','page','status','detail','links'],portal_checks)
        write_csv('discovery_strategies',['institution','strategy','status','detail'],((n,d.split(':',1)[0],st,d) for n,st,d in c.execute('SELECT name,status,detail FROM v5_discovery WHERE run=?',(run,))))
        write_csv('recruitment_inventory',['name','url','class','last_checked','last_status','body_hash'],((n,u,url_class(u,t,sn),stamp,status,h) for n,u,t,sn,stamp,status,h in c.execute('SELECT i.name,i.url,i.title,i.snippet,s.stamp,s.status,s.body_hash FROM v5_inventory i LEFT JOIN v10_state s ON i.name=s.name AND i.url=s.url')))
        header=['name','url','review_bucket','score','deadline','funding_status','title','last_checked','verification_pass','successful_advertisement_passes','application_documents','deadline_evidence','funding_evidence','eligibility','live_status','parent_source']
        ranked=[];shortlist=[]
        for (n,u),x in latest.items():
            score=x['compatibility_score']
            deadline=x['deadline']
            funding=x['funding_status']
            documented=[k for k,v in x['application_document_mentions'].items() if v]
            is_open=deadline!='unknown' and ';' not in deadline and deadline>=str(datetime.datetime.now(datetime.timezone.utc).date())
            funded=funding in ('explicit fully funded wording','salaried doctoral contract with duration')
            parent=x.get('project_source_parent','')
            parent_current=not parent or (visits_by.get((n,parent,3))=='ok' and (n,parent) in current_bodies and not CLOSED.search(current_bodies[n,parent]))
            rechecked=x['rechecked_in_pass3'] and good.get((n,u),False) and parent_current
            confirmed=rechecked and score>=60 and is_open and funded and bool(documented) and not x['historical_url_flag'] and not x.get('collective_call',False)
            bucket='shortlist; live page rechecked' if confirmed else 'manual review' if score>=60 else 'lower score review'
            live=x['live_status'] if good.get((n,u),False) and parent_current else 'latest advertisement or parent check failed or rejected'
            row=[n,u,bucket,score,deadline,funding,x['title'],x['last_checked'],x['verification_pass'],','.join(map(str,x['successful_advertisement_passes'])),'; '.join(documented),' | '.join(x['deadline_evidence']),' | '.join(x['funding_evidence']),x['eligibility'],live,x.get('project_source_parent','')]
            ranked.append(row)
            if confirmed: shortlist.append(row)
        write_csv('ranked_review',header,sorted(ranked,key=lambda x:(-x[3],x[0],x[1])))
        write_csv('shortlist',header,sorted(shortlist,key=lambda x:(-x[3],x[4],x[0])))
        write_csv('watchlist_coverage',['name','url','last_score','title','last_known_deadline','pass1','pass2','pass3','status'],((n,u,score,t,d,visits_by.get((n,u,1),'not_attempted'),visits_by.get((n,u,2),'not_attempted'),visits_by.get((n,u,3),'not_attempted'),'current valid advertisement' if good.get((n,u),False) else 'not currently verified') for n,u,score,t,d in c.execute('SELECT name,url,score,title,deadline FROM v17_watch')))
        write_csv('linked_documents',['institution','document_url','pass','parent_url','status'],document_rows)
        sql_csv('document_inventory','SELECT name,parent,child,kind,label,last_seen FROM v17_links')
        # Coverage is explicitly at institution and identified department level.
        counts=defaultdict(int)
        for (n,u,p),st in visits_by.items():
            if st=='ok':counts[n,p]+=1
        inv=defaultdict(list)
        for n,u,t,sn in c.execute('SELECT name,url,title,snippet FROM v5_inventory'):
            if n in REGISTRY:inv[n].append((u,t or '',sn or ''))
        dept=[]
        for n in names:
            for field,pattern in DEPT_PATTERNS.items():
                urls={u for u,t,sn in inv[n] if re.search(pattern,' '.join((u,t)),re.I) and url_class(u,t,sn)=='department_or_group'}
                seen={u for u in urls if any(visits_by.get((n,u,p))=='ok' for p in (1,2,3))}
                dept.append((n,field,len(urls),len(seen),'identified links fetched; completeness unknown' if seen else 'not established'))
        write_csv('department_coverage',['institution','department','identified_urls','successful_urls','status'],dept)
        write_csv('institutions',['name','run','inventory_urls','pass1_ok','pass2_ok','pass3_ok','status'],((n,run,len(inv[n]),counts[n,1],counts[n,2],counts[n,3], 'all three passes retrieved pages; completeness unknown' if all(counts[n,p]>0 for p in (1,2,3)) else 'partial or no retrieval' if n in active else 'outside configured limit') for n in names))
    def build_queue(phase):
        groups=defaultdict(list)
        monitored=watch_rows()
        live_docs={(n,u) for n,u in c.execute("SELECT name,child FROM v17_links WHERE last_seen=? AND kind='project_document'",(run,))}
        # Rank a verified/deferred department link independently per discipline.
        field_best={}
        rows=c.execute('SELECT i.name,i.url,i.title,i.snippet,s.stamp FROM v5_inventory i LEFT JOIN v10_state s ON i.name=s.name AND i.url=s.url').fetchall()
        for n,u,t,sn,stamp in rows:
            if n not in active or (n,u,phase) in visits_by:continue
            if not canonical(u) or not allowed_host(n,urlsplit(u).hostname,REGISTRY[n]):continue
            kind=url_class(u,t,sn); text=(t or '')+' '+u
            fields=[f for f,pat in DEPT_PATTERNS.items() if re.search(pat,text,re.I)]
            if (n,u) in monitored or phase==3 and (n,u) in latest and latest[n,u]['compatibility_score']>=60:
                priority=0
            elif (n,u) in live_docs:priority=1
            elif u in roots[n]:priority=2
            elif kind in ('archive','deferred'):continue
            else:
                priorities={1:{'portal':3,'vacancy':4,'department_or_group':5,'homepage':2},2:{'department_or_group':3,'vacancy':4,'portal':5,'homepage':2},3:{'vacancy':3,'department_or_group':4,'portal':5,'homepage':2}}
                priority=priorities[phase].get(kind,6)
            scientific=0 if TOPIC.search(text) or re.search(r'nanocrystal|nanoparticle|soft.matter|simulation|computational|coarse.grain|colloid',text,re.I) else 1
            score=(priority,scientific,0 if fields else 1,stamp or '',u)
            groups[n].append(score)
            if kind=='department_or_group':
                for f in fields:
                    k=(n,f)
                    if k not in field_best or score<field_best[k]:field_best[k]=score
        for (n,f),score in field_best.items():
            groups[n].append((3 if phase==2 else 4,*score[1:]))
        cap=max(10,int(os.getenv('URL_CAP_PER_PHASE','65')))
        queues={}
        for n,rows in groups.items():
            unique={}
            for item in rows:
                u=item[-1]
                if u not in unique or item<unique[u]:unique[u]=item
            ordered=sorted(unique.values())
            priority=[x for x in ordered if x[0]<=2]
            extra=[x for x in ordered if x[0]>2]
            remaining=max(0,cap-phase_counts[n,phase]-len(priority))
            picked=priority+extra[:remaining]
            if picked:queues[n]=deque(x[-1] for x in picked)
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
        workers=max(1,min(24,int(os.getenv('CRAWL_WORKERS','20'))))
        # Iterative waves: new links can be visited in the same pass, whereas
        # V16 built just one queue and discarded spare runtime.
        maxwaves=max(1,int(os.getenv('CRAWL_WAVES','4')))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for wave in range(maxwaves):
                if time.monotonic()>=end:break
                queue=build_queue(phase)
                if not queue:break
                c.executemany('INSERT OR IGNORE INTO v10_plan VALUES (?,?,?,?)',((run,phase,n,u) for n,u in queue));c.commit()
                for i in range(0,len(queue),workers):
                    if time.monotonic()>=end:break
                    for result in pool.map(fetch,queue[i:i+workers]):record(phase,result)
        for n in active:
            hits=sum(st=='ok' for (name,u,p),st in visits_by.items() if name==n and p==phase)
            log_discovery(n,'ok' if hits else 'not_completed',f'direct_pass_{phase}: {hits} successful pages')
        c.commit();report()
    # Optional Firecrawl only after direct pass 1; circuit breaker on HTTP 402.
    # Limit it to a small fraction of the available run time.
    start=time.monotonic()
    span=max(0,STOP-start-180)
    execute_phase(1,start+span*.30)
    api_end=min(start+span*.37,time.monotonic()+300)
    for n in names:
        if n not in active:continue
        for strategy in ('portal','department','group'):
            if not KEY or API_DISABLED or API_CALLS>=API_MAX or time.monotonic()>=api_end:
                log_discovery(n,'not_attempted',strategy+': optional API unavailable or budget exhausted; direct crawl continues')
                continue
            _,st,detail,found=discover((n,'https://'+REGISTRY[n]+'/',strategy))
            log_discovery(n,st,detail);add_rows(found)
    c.commit()
    execute_phase(2,start+span*.66)
    execute_phase(3,start+span)
    report()
    c.close()
    print('V18-public finished. See institutions.csv, department_coverage.csv, ranked_review.csv and shortlist.csv. Coverage is bounded, not exhaustive.',flush=True)

if __name__=='__main__':
    main()
