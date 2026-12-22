# SPDX-License-Identifier: MIT
"""Reconstruct candidate order, adjudicated dates and paired gaps from field flags."""
from pathlib import Path
import hashlib,json,re,datetime,statistics,sys
import xml.etree.ElementTree as ET,unicodedata
from collections import Counter
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):return json.loads(p.read_text(encoding='utf-8-sig'))
date=datetime.date.fromisoformat
def forms():
 return {
 'DBSCAN':(['DBSCAN','density based spatial clustering of applications with noise'],r'\bdbscan\b|\bdensity based spatial clustering of applications with noise\b'),
 'HDBSCAN':(['HDBSCAN','hierarchical density based spatial clustering','hierarchical DBSCAN'],r'\bhdbscan\b|\bhierarchical density based spatial clustering\b|\bhierarchical dbscan\b'),
 'tSNE':(['t-SNE','tSNE','t distributed stochastic neighbor embedding','t distributed stochastic neighbour embedding'],r'\bt ?sne\b|\bt distributed stochastic neighbou?r embedding\b'),
 'UMAP':(['UMAP','uniform manifold approximation and projection'],r'\bumap\b|\buniform manifold approximation and projection\b'),
 'LOF':(['LOF','local outlier factor'],r'\blof\b|\blocal outlier factors?\b'),
 'IF':(['isolation forest','isolation forests','iForest'],r'\bisolation forests?\b|\biforest\b'),
 'XGBoost':(['XGBoost','extreme gradient boosting'],r'\bxgboost\b|\bextreme gradient boosting\b'),
 'CatBoost':(['CatBoost','categorical boosting'],r'\bcatboost\b|\bcategorical boosting\b')}
def normalize(s):return ' '.join(re.sub(r'[^a-z0-9]+',' ',unicodedata.normalize('NFKC',s).lower()).split())
def test(name,s):
 x=normalize(s)
 if name=='DBSCAN':x=re.sub(r'\bhierarchical dbscan\b',' ',x)
 return bool(re.search(forms()[name][1],x))
def query(name,arm):
 terms=forms()[name][0]
 phrases=[prefix+':"'+z+'"' for z in terms for prefix in (['ti'] if arm=='T' else ['ti','abs'])]
 return 'cat:astro-ph* AND submittedDate:[199001010000 TO 202512312359] AND ('+' OR '.join(phrases)+')'
def parse(data):
 v=ET.fromstring(data)
 ns={'a':'http://www.w3.org/2005/Atom','ar':'http://arxiv.org/schemas/atom','op':'http://a9.com/-/spec/opensearch/1.1/'}
 total=int(v.findtext('op:totalResults',None,ns))
 rows=[]
 for e in v.findall('a:entry',ns):
  def get(t):return ' '.join(e.findtext('a:'+t,'',ns).split())
  code=re.sub(r'^https?://arxiv\.org/abs/','',get('id'))
  uid=re.sub(r'v\d+$','',code)
  assert re.fullmatch(r'(?:[a-z-]+(?:\.[A-Z]+)?/\d{7}|\d{4}\.\d{4,5})',uid),uid
  cats=[x.attrib['term'] for x in e.findall('a:category',ns)]
  assert get('published')<'2026' and any(k.startswith('astro-ph')for k in cats)
  rows.append(dict(id=uid,version=code,pub=get('published'),change=get('updated'),title=get('title'),abstract=get('summary'),cats=cats))
 assert len(rows)==min(total,200)
 assert [x['pub'] for x in rows]==sorted(x['pub'] for x in rows)
 return total,rows

def project(path, recorded, name, keep):
    """Only retain matched fields, bibliographic keys and first-six titles."""
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == recorded
    total, rows = parse(raw)
    assert total == len(rows)
    data = []
    for row in rows:
        data.append({
            "id": row["id"], "pub": row["pub"], "version": row["version"],
            "cats": row["cats"], "title": row["title"] if row["id"] in keep else "",
            "ti": test(name, row["title"]), "ab": test(name, row["abstract"]),
        })
    return data


def extract(R0, M0):
    """Optional raw replay against exact original Atom responses supplied locally."""
    keep = {row["id"] for row in load(R0/"candidates.json")}
    projections = {}
    for item in load(R0/"requests.json"):
        name = item["name"]
        key = name + "_" + item["arm"]
        projections[key] = project(M0/(key + ".xml"),item["sha"],name,keep)
    projections["tu"] = project(M0/"0902.4764.xml", load(R0/"tu.json")["sha"], "LOF", set())
    return projections


def verify(R0, M0=None):
 flags = load(R0/"indexed-fields.json")
 if M0 is not None:
  assert extract(R0,M0)==flags
 q=load(R0/'judgements.json')
 pre=load(R0/'start.json');f=load(R0/'frozen.json')
 assert sha(R0/'protocol.md')==pre['protocol']
 assert sha(R0/'search.py.txt')==pre['method']
 assert pre['at']<f['at']<q['at']
 assert sha(R0/'arms.json')==f['arms'] and sha(R0/'candidates.json')==f['candidates']
 papers=load(R0/'papers.json')
 registered=load(R0/'arms.json')
 sample=load(R0/'candidates.json')
 files={(v['name'],v['arm']):v for v in load(R0/'requests.json')}
 equal={};found={};pub={};candidates=[];index={'A':Counter(),'T':Counter()}
 for name in forms():
  used={}
  for arm in 'AT':
   v=files[name,arm]
   assert query(name,arm)==v['query']
   rows=flags[name+'_'+arm]
   n=len(rows)
   assert all(x['pub']<'2026' and any(c.startswith('astro-ph') for c in x['cats']) for x in rows)
   assert len({x['id'] for x in rows})==n
   assert [x['pub'] for x in rows]==sorted(x['pub'] for x in rows)
   assert n==len(rows)==v['obtained']==v['count'] and n<200
   for row in rows:
    uid=row['id']
    assert row==used.setdefault(uid,row)
    assert pub.setdefault(uid,row['pub'][:10])==row['pub'][:10]
  seq=sorted(used.values(),key=lambda z:(z['pub'],z['id']))
  found[name]={}
  for arm in 'AT':
   entries=[x for x in seq if x['ti'] or (arm=='A' and x['ab'])]
   found[name][arm]=[x['id']for x in entries]
   index[arm].update(found[name][arm])
   for j,x in enumerate(entries[:6],1):
    candidates.append(dict(method=name,arm=arm,idx=j,**{k:x[k]for k in ('id','pub','version','title','cats')}))
  assert set(found[name]['T'])<=set(found[name]['A'])
 assert registered==found and sample==candidates
 tu=load(R0/'tu.json')
 assert tu['at']>q['at']
 item,=flags['tu']
 assert item['id']=='0902.4764' and not item['ti'] and not item['ab']
 assert item['pub']=='2009-02-27T06:55:22Z'
 assert (date(pub['2006.08238'])-date(item['pub'][:10])).days==tu['difference']==4126
 result={}
 for name,(anchor,link,who,a,t)in q['methods'].items():
  d=dict(anchor=anchor,link=link,source=who)
  for arm,ev in [('A',a),('T',t)]:
   ids=found[name][arm]

   if ev is None:
    assert not ids
    d[arm]=None
    continue
   u,p,pages,outcome,kind=ev
   # Only count explicitly adjudicated endpoints. Every *earlier* item needs a reason.
   assert u in ids[:6] and p<=papers[u]['pages']
   for prev in ids[:ids.index(u)]:
    why=q['remarks'][prev]
    assert why[0]==name and not why[1] and why[3] and prev in papers
   assert u not in q['remarks'] or q['remarks'][u][1]
   lag=date(pub[u]).year-int(str(anchor)[:4])
   days=(date(pub[u])-date(anchor)).days if isinstance(anchor,str)else None
   d[arm]=dict(uid=u,date=pub[u],year_lag=lag,day_lag=days,proof=papers[u]['source']+'#page='+str(p),
                pages=pages,kind=kind,observation=outcome)
  d['diff']=(date(d['T']['date'])-date(d['A']['date'])).days if t else None
  d['censor']=None if t else (date('2025-12-31')-date(d['A']['date'])).days
  d['size']={arm:len(found[name][arm])for arm in 'AT'}
  result[name]=d
 for u,(label,ok,pg,note) in q['remarks'].items():
  assert u in found[label]['T'][:6] and u in papers
  if ok:
   assert u==found[label]['T'][1]
   equal[label]=dict(uid=u,date=pub[u],days=(date(pub[u])-date(result[label]['A']['date'])).days)
 common={n:v['diff']for n,v in result.items()if v['diff']is not None}
 def calc(M):
  p=sorted(M.values());s=list(M)
  return dict(gaps=p,median=statistics.median(p),
              omit={k:statistics.median([M[z]for z in s if z!=k])for k in s})
 eligible=list(common)
 from itertools import combinations
 flips=[(x,y)for x,y in combinations(eligible,2)
        if (result[x]['A']['date']>result[y]['A']['date'])!=(result[x]['T']['date']>result[y]['T']['date'])]
 variants={name:calc({**common,name:v['days']})for name,v in equal.items()}
 summary={k:dict(assignments=sum(c.values()),unique=len(c),hist=dict(sorted(Counter(c.values()).items()))) for k,c in index.items()}
 return json.loads(json.dumps(dict(events=result,summary=summary,paired=calc(common),alternates=equal,variant_summaries=variants,flips=flips)))

DATA = Path(__file__).resolve().parent / "data" / "astronomy"


def check(atom_dir=None):
    if not __debug__:
        raise RuntimeError("Please keep Python assertions enabled.")
    out = verify(DATA, atom_dir)
    assert out == load(DATA/"clock-results.json")
    return out


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atom-dir", type=Path, help="optionally re-read the original 17 local XML files")
    args = parser.parse_args()
    result = check(args.atom_dir)
    print("PASS", result["paired"], result["flips"])
