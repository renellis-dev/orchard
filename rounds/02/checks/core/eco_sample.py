from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

import urllib.request as request,urllib.parse as parse,unicodedata
import xml.etree.ElementTree as et
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
a=m/'environment'
b=r/'environment'
api='https://www.ebi.ac.uk/europepmc/webservices/rest/'
seed='orchard-20261221-redundancy-v1'
topics=dict(F='TITLE_ABS:"flood"',G='TITLE_ABS:"groundwater potential"',S='(TITLE_ABS:"landfill" OR (TITLE_ABS:"site selection" AND (TITLE_ABS:"wind" OR TITLE_ABS:"solar" OR TITLE_ABS:"photovoltaic" OR TITLE_ABS:"hydropower")))')
def full(sub):
 return sub+' AND (TITLE_ABS:"AHP" OR TITLE_ABS:"analytical hierarchy process" OR TITLE_ABS:"analytic hierarchy process") AND FIRST_PDATE:[2022-01-01 TO 2025-12-31] AND OPEN_ACCESS:Y AND IN_EPMC:Y'
def get(url,path):
 if path.is_file():return 'cache'
 for backoff in [1,3,6,10]:
  try:
   with request.urlopen(request.Request(url,headers={'User-Agent':'Orchard/0.2 independent research'}),timeout=28) as resp:
    body=resp.read()
    if path.suffix=='.xml':
     if et.fromstring(body).tag.split('}')[-1] not in ['article','articles']:raise ValueError('xml article')
    else:json.loads(body)
    save(path,body)
    return 'ok'
  except Exception as ex:
   err=repr(ex)[:100]
   if getattr(ex,'code',0) in (403,404,410):break
   time.sleep(backoff)
 return err
def name(s):return re.sub('[^a-z0-9]','',unicodedata.normalize('NFKC',s.casefold()))
def h(purpose,key):return hashlib.sha256(f'{seed}|{purpose}|{key}'.encode()).hexdigest()
def exclude():
 ex=load(r/'excluded.json')
 ids=set(ex['ids']); names=set(ex['names'])
 for f in ['scout','feedback']:
  for p in sorted((m/f).glob('*.json')):
   v=load(p)
   if isinstance(v,dict) and 'message'in v:
    for x in v['message']['items']:
     ids.add(x.get('DOI','').lower().strip());names.add(name((x.get('title')or[''])[0]))
 return ids,names
def draw():
 ids,names=exclude();seen=set();kept=[];details={}
 for key,query in topics.items():
  url=api+'search?'+parse.urlencode(dict(query=full(query),format='json',pageSize=100,resultType='lite'))
  path=a/(key+'.json');get(url,path)
  raw=load(path);items=raw['resultList']['result']
  assert raw['hitCount']==len(items)
  candidates=[]
  for x in sorted(items,key=lambda t:(h('draw',t.get('doi','').lower().strip()),t.get('pmcid',''))):
   pm=x.get('pmcid','');doi=x.get('doi','').lower().strip();t=x.get('title','');nt=name(t)
   if not(pm and re.fullmatch(r'PMC\d+',pm) and doi and nt) or doi in ids or nt in names or pm in seen:continue
   candidates.append(dict(stratum=key,pmc=pm,doi=doi,title=t,draw=h('draw',doi)))
   seen.add(pm);ids.add(doi);names.add(nt)
  kept+=candidates[:10]
  details[key]=dict(api=url,count=len(items),unique=len(candidates),included=min(10,len(candidates)),sha256=sha(path))
 pop=[dict(id=f'P{i+1:02d}',**x)for i,x in enumerate(sorted(kept,key=lambda x:h('alias',x['doi'])))]
 dump(b/'flow.json',details);dump(b/'cohort.json',pop)
 print([(k,d['count'],d['unique'],d['included'])for k,d in details.items()])
 return pop
def clean(s):return ' '.join(s.split())
def txt(e):return clean(''.join(e.itertext())) if e is not None else ''
def root_of(path):
 root=et.parse(path).getroot()
 for e in root.iter():e.tag=e.tag.split('}')[-1]
 return root
def tables(root):
 for i,t in enumerate(root.findall('.//table-wrap')):
  rows=[]
  for tr in t.findall('.//tr'):
   row=[]
   for cell in tr:
    if cell.tag in ('td','th'):
     row.append(txt(cell))
     row+=['']*(min(200,int(cell.get('colspan','1')))-1)
   if row:rows.append(row)
  yield dict(k=i+1,label=txt(t.find('label')),cap=txt(t.find('caption')),rows=rows,foot=txt(t.find('table-wrap-foot')))
def num(x):
 s=x.replace(' ','').replace('⁄','/').replace('∕','/').replace('−','-').strip('%')
 if re.fullmatch(r'(\d+(\.\d*)?|\.\d+)(/\d+)?',s) and len(s)<14:
  try:return float(Fraction(s))
  except (ValueError,ZeroDivisionError):pass
 return 0.
def structural(rows):
 # Scan square windows on the rows containing at least three positive numbers
 v=[[num(cell)for cell in row]for row in rows]
 v=[row for row in v if sum(x>0 for x in row)>=3]
 best=0
 for i,row in enumerate(v):
  for j,x in enumerate(row):
   if x!=1:continue
   for n in range(3,min(len(v)-i,len(row)-j,24)+1):
    sq=[rr[j:j+n]for rr in v[i:i+n]]
    if any(len(rr)!=n or rr[k]!=1 for k,rr in enumerate(sq)):break
    if not all(.08<=q<=10 for rr in sq for q in rr):break
    pairs=[abs(sq[k][l]*sq[l][k]-1)<=.06 for k in range(n)for l in range(k)]
    best=max(best,4+3*(sum(pairs)>=.8*len(pairs))+2*(n>=5)+int(n>=8))
 return best
def assess(root):
 tb=list(tables(root)); text=' '.join(txt(x)for x in root.findall('.//body')).lower()
 caps=' '.join(t['cap']for t in tb).lower()
 signals=(r'pair[\s-]*wise|pair[\s-]*comparison',r'\bmatri[xc]',r'consistency ratio|\bcr\b',r'weight|priorit',r'eigen|geometric mean')
 T=sum(1*(re.search(p,text)is not None)+2*(re.search(p,caps)is not None)for p in signals)
 G=max([0]+[structural(t['rows'])for t in tb])
 G+=int(bool(re.search(signals[2],text)))+int(bool(re.search(signals[3],caps)))
 return T,G,tb
def acquire(x):
 ident=x['id'];path=a/(ident+'.xml')
 status=get(api+x['pmc']+'/fullTextXML',path)
 T=G=0;checksum=None
 if path.exists():
  root=root_of(path)
  T,G,tb=assess(root)
  save(a/(ident+'.json'),json.dumps(tb,ensure_ascii=False))
  checksum=sha(path)
 return dict(id=ident,stratum=x['stratum'],T=T,G=G,tie=h('tie',x['doi']),access=status,xml=checksum)
def choose(rows):
 for key in topics:
  for arm in 'TG':
   group=sorted([x for x in rows if x['stratum']==key],key=lambda x:(-x[arm],x['tie']))
   for i,x in enumerate(group):x[arm+'3']=int(i<3)
 return rows
def run():
 assert not (b/'locked.json').exists()
 stamp=load(b/'start.json')
 assert stamp['code']==sha(Path(__file__)) and stamp['plan']==sha(b/'protocol.md')
 pop=draw()
 with ThreadPoolExecutor(max_workers=2)as pool: data=list(pool.map(acquire,pop))
 rank=b/'rank.json'
 dump(rank,choose(data))
 dump(b/'locked.json',dict(time=now(),**{p.name:sha(p)for p in [rank,b/'start.json',b/'cohort.json',b/'flow.json']}))
 print(len(data),Counter(x['access']for x in data),sha(rank))
if __name__=='__main__':run()
