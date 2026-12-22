"""Screen the fixed JATS cohort in alias order; never open rank data here."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from field_scope import parse_jats, A,B,plain,term
from common import *
import unicodedata
def normalize(s):
 return ' '.join(unicodedata.normalize('NFKC',s).split())
# High-recall probes. Publication ranking is kept separate.
ka=r'(?:kapp?a|kap{1,2}h?a|[κϰкΚ]α?|\bk[\s_\-–.]*hat\b|\b(?:k|kac|kc|ksi|kco|kstat)\s*(?:statistic|score|coefficient|measure|value|index|[=:]\s*0[.,]))'
target=r'(?:overall.{0,14}accura|general accura|total accura|global accura|\bOA\b|overall.{0,14}performance|accuracy.{0,15}(?:[%\d]|achiev)|classif.{0,24}(?:matri|accura))'
abbrev=r'\b(?:k|kc|ki|khat|ka|ks|kac|kco|kcoe|kcoef|kpc)\b'
mat=r'confus|matri|tabulat|(?:(?:error|test|map|training|referenc|truth|verif|valid|classif|sample|accurac|land cover|land use|LULC|ground|point|predict|observ|compar|assess|producer|user|random).{0,36}(?:data|result|coun|assess|accur|class|matrix|point|sample|train|pixel|verif|statist|referen|valid|ground|error|area|size|resol|cover|use|map|vs\.?|actual))'
def numeral(s):
 x=normalize(s).replace(',','').replace(' ','')
 return bool(re.fullmatch(r'(?:[0-9]+(?:\.0+)?|[-–—−]|[.…]+)',x))
def brief_table(t):
 rows=t['rows'];s=normalize(' '.join(' '.join(row)for row in rows));c=normalize(t['caption']);a=c+' '+s+' '+t['foot']
 # broad AND loose: dense rows of integers, manual check of labels, common headers,
 # compact tables, combined blocks, or alternate spellings.
 N=[sum(map(numeral,r))for r in rows]
 ct=sum(n>=2 for n in N)
 K=bool(re.search(ka,a,re.I));OA=bool(re.search(target,a,re.I));abbr=bool(re.search(abbrev,s,re.I))
 M=bool(re.search(mat,c,re.I) or re.search(r'producer|commission|omission|user|overall acc|reference data|ground truth|\bo.a\.?\b',s,re.I))
 n=len(rows);l=max(map(len,rows),default=0)
 return dict(n=n,l=l,ct=ct,sig=''.join(q for q,u in zip('IKOMk',[ct>=2,K,OA,M,abbr])if u),caption=c,maxint=max(N,default=0))
import xml.etree.ElementTree as ET
from field_scope import text as txt
def recover(path,d):
 if not d:return d
 root=ET.fromstring(path.read_bytes())
 for e in root.iter():e.tag=e.tag.split('}')[-1]
 if root.tag=='articles':root=root.find('article')
 b=root.find('body')
 ids={v for k in b.iter('xref')for v in k.get('rid','').split()}
 added=[]
 for t in root.findall('./floats-group/table-wrap'):
  if not t.get('id')in ids:continue
  rows=[]
  for tr in t.findall('.//tr'):
   row=[txt(e)for e in tr if e.tag in ('td','th')]
   if row:rows.append(row)
  d['tables'].append(dict(label=txt(t.find('label')),caption=txt(t.find('caption')),rows=rows,foot=txt(t.find('table-wrap-foot')),external=t.get('id')))
  added.append(txt(t))
 d['body']=' '.join([d['body']]+added)
 return d
def make():
 assert (B/'rank.lock.json').exists()
 dir0=A/'blind';out={}
 for v in load(B/'retrieval.json'):
  f=v['id'];p=A/(f+'.xml')
  if not p.exists():out[f]=None;continue
  assert sha(p)==v['digest']
  d=recover(p,parse_jats(p))
  if d is None:out[f]=None;continue
  all0=' '.join(normalize(d[y])for y in ('title','abstract','body'))
  s={'k':len(re.findall(ka,all0,re.I)),'o':len(re.findall(target,all0,re.I)),'i':len(all0),'tab':[brief_table(t)for t in d['tables']]}
  out[f]=s
  dump(dir0/(f+'.json'),d)
 dump(B/'blind.json',out)
def doc(i):return load(A/'blind'/(f'L{int(i):03d}.json'))
def content(i):
 d=doc(i)
 return ' '.join(normalize(d[y])for y in ('title','abstract','body'))
def tab(i,k):
 t=doc(i)['tables'][k-1]
 print(i,k,t['label'],t['caption'][:250])
 for j,row in enumerate(t['rows']):print(j,'|'.join(row))
 if t['foot']:print(t['foot'][:300])
def tabs(*pairs):
 for t in pairs:tab(*t)
def clips(i,pat=ka,b=75,a=105,n=6,extra=False):
 s=content(i);ix=0;z=0;L=[]
 for m in re.finditer(pat,s,re.I):
  if m.start()>=ix:
   if z>=n:break
   z+=1;ix=m.end()+a
   t=s[max(0,m.start()-b):ix];L.append(t)
 print(f'{i:03}', ' / '.join(L))
 if extra:
  for j,t in enumerate(doc(i)['tables'],1):
   u=brief_table(t)
   if set(u['sig'])&set('KOk'):
    print(j, t['caption'][:70],[(k,' '.join(row)[:110])for k,row in enumerate(t['rows'])if re.search(pat,' '.join(row),re.I)][:5])
def run_table(i,j,s):
 t=doc(i)['tables'][j-1]
 return f"{i}.{j} "+s['sig']+' '+str(s['n'])+'x'+str(s['l'])+' '+s['caption'][:73]+' / '+'|'.join(t['rows'][0]if t['rows']else [])[:60]
if __name__=='__main__':make()
