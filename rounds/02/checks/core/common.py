from pathlib import Path
import sys,os,json,csv,io,re,hashlib,datetime,math,time,itertools,zipfile
from collections import Counter,defaultdict
w=Path(__file__).resolve().parent
sys.path.insert(0,str(w))
ROOT=w.parents[3]
r=Path(os.environ['ORCHARD_CHECK_DIR']).resolve()
o=w.parents[1]/'tables'
m=r/'materials'
W,M,R,O=w,m,r,o
def read(p):return Path(p).read_text(encoding="utf-8-sig")
def load(p):return json.loads(read(p))
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(p,s):
 p=Path(p);assert p.resolve().is_relative_to(r) and not p.is_symlink()
 p.parent.mkdir(exist_ok=True,parents=True)
 p.write_bytes(s if isinstance(s,bytes) else (s.rstrip()+'\n').encode('utf8'))
def dump(p,d):save(p,json.dumps(d,ensure_ascii=False,indent=2))
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds")
def table(p,rows):
 s=io.StringIO();out=csv.DictWriter(s,fieldnames=list(rows[0]),lineterminator='\n');out.writeheader();out.writerows(rows);save(p,s.getvalue())
