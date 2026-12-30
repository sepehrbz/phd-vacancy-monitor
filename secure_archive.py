"""Authenticated encrypted ZIP bundles. Never put a password on a command line."""
import argparse
from contextlib import closing
import getpass
import io
import os
from pathlib import Path, PurePosixPath
import secrets
import sqlite3
import tempfile
import zipfile

from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC
from cryptography.hazmat.primitives import hashes

MAGIC = b"PHDMON18\x00"
MAX_ARCHIVE = 400 * 1024 * 1024
MAX_EXPANDED = 3 * 1024 * 1024 * 1024

def password():
    value = os.environ.get("REPORT_PASSWORD")
    if not value and os.environ.get("CI"):
        raise ValueError("Encryption key is required in CI.")
    if not value:
        value = getpass.getpass("Report password: ")
    if len(value) < 24:
        raise ValueError("Encryption key is missing or too short.")
    return value.encode("utf-8")

def key(pw, salt):
    return PBKDF2HMAC(algorithm=hashes.SHA256(), length=32, salt=salt,
                      iterations=600_000).derive(pw)

def encrypt(data, pw):
    if len(data) > MAX_ARCHIVE:
        raise ValueError("Compressed archive exceeds the configured storage safety limit.")
    salt, nonce = secrets.token_bytes(16), secrets.token_bytes(12)
    header = MAGIC + salt + nonce
    return header + AESGCM(key(pw, salt)).encrypt(nonce, data, header)

def decrypt(data, pw):
    n = len(MAGIC)
    if len(data) < n+44 or len(data) > MAX_ARCHIVE+64 or not data.startswith(MAGIC):
        raise ValueError("Invalid encrypted archive.")
    salt, nonce = data[n:n+16], data[n+16:n+28]
    return AESGCM(key(pw, salt)).decrypt(nonce, data[n+28:], data[:n+28])

def save_atomic(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        temp = Path(f.name)
        try:
            f.write(data)
            f.close()
            os.replace(temp,path)
        finally:
            temp.unlink(missing_ok=True)

def pack_state(db, output, pw):
    db = Path(db).resolve()
    if not db.is_file():
        raise ValueError("Database missing.")
    with tempfile.TemporaryDirectory() as td:
        snapshot = Path(td)/"search.sqlite"
        with closing(sqlite3.connect(db.as_uri()+"?mode=ro", uri=True)) as source, closing(sqlite3.connect(snapshot)) as destination:
            source.backup(destination)
            if destination.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
                raise ValueError("Database integrity check failed.")
        buf = io.BytesIO()
        with zipfile.ZipFile(buf,"w",zipfile.ZIP_DEFLATED,compresslevel=6) as z:
            z.write(snapshot,"search.sqlite")
        save_atomic(output,encrypt(buf.getvalue(),pw))

def pack_reports(directory, log, output, pw):
    """Encrypt exactly two reports. Include run log inside the technical ZIP.
    On a failed run without finished reports, publish a clearly failed bundle,
    never a misleading empty success report or files from a previous version.
    Existing encrypted archives and state encryption stay compatible.
    """
    import csv
    import json
    import shutil
    directory, log = Path(directory), Path(log)
    positions = directory/"positions.csv"
    technical = directory/"troubleshooting.zip"
    buf = io.BytesIO()
    with tempfile.TemporaryDirectory() as td:
        td=Path(td)
        combined=td/"troubleshooting.zip"
        ready=all(f.is_file() and not f.is_symlink() for f in (positions,technical))
        if ready:
            shutil.copyfile(technical,combined)
            with zipfile.ZipFile(combined,"a",zipfile.ZIP_DEFLATED,compresslevel=6) as inner:
                if inner.namelist().count("run_summary.json")!=1:
                    raise ValueError("Invalid technical report.")
                if log.is_file() and not log.is_symlink() and "crawl.log" not in inner.namelist():
                    inner.write(log,"crawl.log")
        else:
            positions=td/"positions.csv"
            with positions.open("w",encoding="utf-8-sig",newline="") as f:
                w=csv.writer(f)
                w.writerow(["run_status","record_type","message"])
                w.writerow(["failed or incomplete","run_summary","No finalized positions report was produced; inspect troubleshooting.zip."])
            with zipfile.ZipFile(combined,"w",zipfile.ZIP_DEFLATED,compresslevel=6) as inner:
                inner.writestr("run_summary.json",json.dumps({"run_status":"failed or incomplete","message":"Final report pair missing; no vacancy result is asserted."},indent=2))
                if log.is_file() and not log.is_symlink():
                    inner.write(log,"crawl.log")
        with zipfile.ZipFile(buf,"w",zipfile.ZIP_DEFLATED,compresslevel=6) as z:
            z.write(positions,"reports/positions.csv")
            z.write(combined,"reports/troubleshooting.zip",compress_type=zipfile.ZIP_STORED)
        save_atomic(output,encrypt(buf.getvalue(),pw))

def unpack(source, destination, pw, state_only=False):
    source, destination = Path(source), Path(destination)
    if source.stat().st_size > MAX_ARCHIVE+64:
        raise ValueError("Archive exceeds safety limit.")
    data = decrypt(source.read_bytes(),pw)
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        members = z.infolist()
        if state_only and [m.filename for m in members] != ["search.sqlite"]:
            raise ValueError("Invalid database archive.")
        if sum(m.file_size for m in members)>MAX_EXPANDED:
            raise ValueError("Expanded archive exceeds safety limit.")
        paths = []
        for m in members:
            p = PurePosixPath(m.filename)
            if p.is_absolute() or ".." in p.parts or "\\" in m.filename or ":" in m.filename or m.is_dir():
                raise ValueError("Unsafe archive path.")
            target = destination.joinpath(*p.parts)
            if target.exists() or not target.resolve().is_relative_to(destination.resolve()):
                raise ValueError("Destination exists or is unsafe; choose a fresh folder.")
            paths.append(target)
        if len(set(paths)) != len(paths):
            raise ValueError("Duplicate archive paths.")
        for m,target in zip(members,paths):
            target.parent.mkdir(parents=True,exist_ok=True)
            with z.open(m) as f, target.open("xb") as out:
                import shutil
                shutil.copyfileobj(f,out)
    if state_only:
        db = destination/"search.sqlite"
        with closing(sqlite3.connect(db.resolve().as_uri()+"?mode=ro",uri=True)) as c:
            if c.execute("PRAGMA quick_check").fetchall() != [("ok",)]:
                raise ValueError("Restored database integrity check failed.")

def main():
    parser = argparse.ArgumentParser()
    sub = parser.add_subparsers(dest="mode",required=True)
    p=sub.add_parser("pack-state"); p.add_argument("database");p.add_argument("output")
    p=sub.add_parser("pack-reports");p.add_argument("directory");p.add_argument("log");p.add_argument("output")
    for mode in ("unpack","restore-state"):
        p=sub.add_parser(mode);p.add_argument("archive");p.add_argument("destination")
    a=parser.parse_args()
    try:
        pw=password()
        if a.mode=="pack-state":pack_state(a.database,a.output,pw)
        elif a.mode=="pack-reports":pack_reports(a.directory,a.log,a.output,pw)
        else:unpack(a.archive,a.destination,pw,a.mode=="restore-state")
        print("Encrypted archive operation completed.")
    except Exception:
        # Never print secret values, archive contents or private paths to public logs.
        raise SystemExit("Archive operation failed. Check password, input, disk space and integrity.") from None

if __name__=="__main__":
    main()
