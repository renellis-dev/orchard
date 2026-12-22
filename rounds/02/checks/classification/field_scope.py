from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

import urllib.request as request,urllib.parse as parse,unicodedata
import xml.etree.ElementTree as et
from fractions import Fraction as F
from concurrent.futures import ThreadPoolExecutor,as_completed
A=m/'field';B=r/'field'
api='https://www.ebi.ac.uk/europepmc/webservices/rest/'
seed='orchard-land-20261222-kappa-v1'
eras=[(1990,2013),(2014,2017),(2018,2020),(2021,2022),(2023,2024),(2025,2025)]
textquery='(TITLE_ABS:"land use" OR TITLE_ABS:"land cover" OR TITLE_ABS:LULC) AND (TITLE_ABS:Landsat OR TITLE_ABS:Sentinel) AND (TITLE_ABS:classif* OR TITLE_ABS:map*)'
def query(i,j):
 return f'FIRST_PDATE:[{i}-01-01 TO {j}-12-31] AND '+textquery+' AND OPEN_ACCESS:Y AND IN_EPMC:Y'
def h(kind,x):return hashlib.sha256(f'{seed}|{kind}|{x}'.encode()).hexdigest()
def plain(x):return unicodedata.normalize('NFKC',x.casefold())
def key(x):return re.sub('[^a-z0-9]','',plain(x))
def excluded():
 ex=load(r/'excluded.json')
 ids=set(ex['ids']); names=set(ex['names']);pm=set()
 for f in ['scout','feedback']:
  for p in sorted((m/f).glob('*.json')):
   v=load(p)
   if isinstance(v,dict) and 'message'in v:
    for x in v['message']['items']:
     ids.add(x.get('DOI','').lower().strip());names.add(key((x.get('title')or[''])[0]))
 for c in 'FGS':
  for x in load(m/'environment'/f'{c}.json')['resultList']['result']:
   ids.add(x.get('doi','').lower().strip());names.add(key(x.get('title','')));pm.add(x.get('pmcid',''))
 for f in ['200篇筛选台账','环境留出30篇']:
  for x in csv.DictReader(io.StringIO(read(o/(f+'.csv')))):
   ids.add(x.get('doi',x.get('DOI','')).lower().strip())
 return ids,names,pm
def fetch(url,path):
 if path.is_file():return 'cache'
 for pause in (2,6,12,None):
  try:
   with request.urlopen(request.Request(url,headers={'User-Agent':'Orchard/0.2, research audit, public records'}),timeout=25) as resp:
    raw=resp.read(12000001)
    if len(raw)>12000000:return 'size-limit'
    if path.suffix=='.xml':
     if et.fromstring(raw).tag.split('}')[-1]not in ('article','articles'):raise ValueError('XML document')
    else:json.loads(raw)
    save(path,raw);return 'ok'
  except Exception as e:
   msg=repr(e)[:140]
   if getattr(e,'code',0)in(403,404,410) or pause is None:return msg
   time.sleep(max(30 if getattr(e,'code',0)==429 else 0,pause))
def cohort():
 ids,names,pm=excluded();pool=[];counts=[]
 for k,(i,j) in enumerate(eras,1):
  url=api+'search?'+parse.urlencode(dict(query=query(i,j),format='json',pageSize=1000,resultType='lite'))
  dest=A/f'era{k}.json'
  status=fetch(url,dest);assert dest.exists(),status
  v=load(dest);q=v['resultList']['result']
  assert len(q)==v['hitCount']
  cc=Counter()
  for t in sorted(q,key=lambda a:(a.get('firstPublicationDate',''),a.get('pmcid',''),a.get('doi',''))):
   doi=t.get('doi','').lower().strip();pmc=t.get('pmcid','');ti=t.get('title','');nt=key(ti);day=t.get('firstPublicationDate','')
   if not (doi and re.fullmatch(r'10\.\d+/\S+',doi)and re.fullmatch(r'PMC\d+',pmc)and nt and re.fullmatch(r'\d{4}-\d\d-\d\d',day)):
    cc['fields']+=1;continue
   if doi in ids or nt in names or pmc in pm:
    cc['overlap']+=1;continue
   assert i<=int(day[:4])<=j
   cc['taken']+=1
   ids.add(doi);names.add(nt);pm.add(pmc)
   pool.append(dict(period=k,doi=doi,pmc=pmc,name=ti,day=day))
  counts.append(dict(k=k,start=i,end=j,total=len(q),n=dict(cc),url=url,digest=sha(dest)))
  print(k,len(q),dict(cc),flush=True);time.sleep(.6)
 items=[dict(id=f'L{i:03d}',**v) for i,v in enumerate(sorted(pool,key=lambda x:h('blind',x['doi'])),1)]
 dump(B/'population.json',items);dump(B/'flow.json',counts)
 dump(B/'population.lock.json',dict(at=now(),n=len(items),sha=sha(B/'population.json'),flow=sha(B/'flow.json')))
 return items
def retrieve(items):
 def one(j,x):
  path=A/(x['id']+'.xml');url=api+x['pmc']+'/fullTextXML'
  t=now();status=fetch(url,path)
  if status!='cache':time.sleep(1.4)
  return dict(id=x['id'],at=t,done=now(),url=url,status=status,bytes=path.stat().st_size if path.exists()else 0,digest=sha(path)if path.exists()else '')
 out=[]
 with ThreadPoolExecutor(max_workers=2)as pool:
  batch=[pool.submit(one,j,x)for j,x in enumerate(items)]
  for rec in as_completed(batch):
   out.append(rec.result())
   if len(out)%25==0:
    print(len(out),Counter(x['status']for x in out),flush=True)
    dump(B/'retrieval-progress.json',sorted(out,key=lambda x:x['id']))
 dump(B/'retrieval.json',sorted(out,key=lambda x:x['id']))
 print('complete',len(out),Counter(x['status']for x in out),flush=True)

def text(e):
 if e is None:return ''
 return ' '.join(''.join(e.itertext()).split())
def parse_jats(path):
 root=et.fromstring(path.read_bytes())
 for n in root.iter():n.tag=n.tag.split('}')[-1]
 if root.tag=='articles':root=root.find('article')
 meta=root.find('./front/article-meta')
 if meta is None or root.find('body')is None:return None
 title=text(meta.find('./title-group/article-title'))
 abst=' '.join(text(e)for e in meta.findall('abstract'))
 body=' '.join(text(z)for z in root.find('body'))
 refs=' '.join(text(z)for z in root.findall('back/ref-list'))
 tables=[]
 for tab in root.findall('.//body//table-wrap'):
  rows=[]
  for tr in tab.findall('.//tr'):
   row=[text(e)for e in tr if e.tag in ('td','th')]
   if row:rows.append(row)
  tables.append(dict(label=text(tab.find('label')),caption=text(tab.find('caption')),rows=rows,foot=text(tab.find('table-wrap-foot'))))
 return dict(title=title,abstract=abst,body=body,refs=refs,tables=tables)
term=r'kapp?a|κ|\bk[\s-]?hat\b'
def rankit(doc):
 if doc is None:return [-1,-1]
 a=' '.join(plain(doc[k])for k in ('title','abstract'));b=plain(doc['body']);c=plain(doc['refs'])
 labels=[plain(v['caption']+' '+' '.join(' '.join(row)for row in v['rows']))for v in doc['tables']]
 count=lambda s:len(re.findall(term,s))
 T=5*(count(a)>0)+min(10,count(b))+6*any(count(s)for s in labels)+int(bool(re.search('cohen|congalton',c)))
 # No direct reference to kappa or OA in the structure score.
 u=b+' '+a
 S=sum(int(bool(re.search(t,u))) for t in [r'producer.?s? (?:class )?accura',r'user.?s? (?:class )?accura',r'omission',r'commission',r'ground truth|validation points|reference sample|validation sample',r'test (?:points|samples|pixels)',r'row total|column total|diagonal'])
 if re.search(r'(?:confusion|error|contingency|classification|validation|accuracy|cross.tabulation) (?:matri|table)',u):S+=3
 if any(re.search(r'(?:confusion|error|contingency|classification|validation|accuracy|cross.tabulation) (?:matri|table)',plain(t['caption'])) for t in doc['tables']):S+=6
 best=0
 for tab in doc['tables']:
  mat=tab['rows']
  ints=[[int(v.replace(',','')) if re.fullmatch(r'\d{1,7}|\d{1,3}(?:,\d{3}){1,2}',v)else None for v in row]for row in mat]
  for i in range(min(7,len(ints))):
   for j in range(5):
    for d in range(2,min(len(mat)-i,16)+1):
     b0=[rr[j:j+d]for rr in ints[i:i+d]]
     if any(len(v)!=d or None in v for v in b0):break
     diagonal=sum(b0[z][z] for z in range(d));turn=sum(map(sum,b0))
     if turn>=10 and 2*diagonal>=turn and sum(int(b0[z][z]>0)for z in range(d))>=max(2,d-1):
      best=max(best,min(8,d)+3*(d>=3)+3*(d>=4)+3*(5*diagonal>=4*turn))
 return [T,S+best]
def ranks(items,scores):
 out=[]
 for block in range(1,7):
  batch=[x for x in items if x['period']==block]
  tie=lambda x:h('ties',x['doi'])
  order=lambda y:sorted(batch,key=lambda x:(y(x['id']),tie(x)))
  rankings=[{x['id']:j for j,x in enumerate(order(lambda i:-scores[i][k]),1)}for k in (0,1)]
  # Reciprocal rank fusion, fixed constant 5.
  c={x['id']:j for j,x in enumerate(order(lambda i:-sum(F(1,5+d[i])for d in rankings)),1)}
  t,s=rankings
  for x in batch:
   i=x['id']
   out.append(dict(id=i,period=block,T=t[i],S=s[i],C=c[i],raw=scores[i]))
 return sorted(out,key=lambda v:v['id'])
def rank_archive():
 items=load(B/'population.json')
 scores={};terms={}
 for x in items:
  i=x['id'];p=A/(i+'.xml')
  d=parse_jats(p)if p.exists()else None
  scores[i]=rankit(d)
  if d:
   terms[i]=[int(bool(re.search(term,plain(d[y]))))for y in ('title','abstract','body','refs')]
  else:terms[i]=None
 dump(B/'rank.json',ranks(items,scores));dump(B/'terms.json',terms)
 dump(B/'rank.lock.json',dict(at=now(),scores=sha(B/'rank.json'),terms=sha(B/'terms.json'),access=sha(B/'retrieval.json')))
 print(len(items),sum(v is not None for v in terms.values()),'ranked',flush=True)
if __name__=='__main__':
 if sys.argv[1]=='first':
  if (B/'population.json').exists():sys.exit('population exists')
  items=cohort()
  retrieve(items)
 if not (B/'rank.lock.json').exists():rank_archive()
