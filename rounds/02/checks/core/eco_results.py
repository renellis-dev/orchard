from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Reconstruct selections, sharp tie intervals and observed counts. Input contains no full articles."""
from eco_sample import choose,h,a,b
def verify():
 for name,value in load(b/'locked.json').items():
  if name!='time':assert sha(b/name)==value
 for name,value in load(b/'labels.lock.json').items():
  if name!='time':assert sha(b/name)==value
 rule=load(b/'start.json')
 assert sha(w/'eco_sample.py')==rule['code'] and sha(b/'protocol.md')==rule['plan']
 labels=load(b/'labels.json')
 by={x['id']:x for x in load(b/'cohort.json')}
 scored=load(b/'rank.json')
 assert len(scored)==len(labels)==len(by)==30
 assert len({z['doi']for z in by.values()})==len({z['pmc']for z in by.values()})==30
 assert all(v['draw']==h('draw',v['doi'])for v in by.values())
 assert [x['id']for x in sorted(by.values(),key=lambda x:h('alias',x['doi']))]==sorted(by)
 assert choose([row.copy()for row in scored])==scored
 roll=[]
 for s in scored:
  i=s['id'];k,n,q=labels[i]
  assert s['tie']==h('tie',by[i]['doi']) and s['stratum']==by[i]['stratum']
  assert bool(k)==bool(n) and (not n or n>=3)
  assert not n or s['xml']
  roll.append(dict(id=i,stratum=s['stratum'],T=s['T'],G=s['G'],T3=s['T3'],G3=s['G3'],usable=int(n>=3),order=n,table_position=k,reason=q,doi='https://doi.org/'+by[i]['doi'],epmc='https://europepmc.org/articles/'+by[i]['pmc'],title=by[i]['title']))
 def stats(rows):
  def count(trial):return sum(x['usable']for x in trial)
  rec=dict(n=len(rows),auditable=count(rows))
  for method in ['T','G','both','TorG','Tonly','Gonly','neither']:
   def included(x):
    t,g=x['T3'],x['G3']
    return {'T':t,'G':g,'both':t and g,'TorG':t or g,'Tonly':t and not g,'Gonly':g and not t,'neither':not(t or g)}[method]
   test=[x for x in rows if included(x)]
   rec[method]=dict(hits=count(test),size=len(test),cases=[v['id'] for v in test])
   if method not in ('T','G')or len(rows)!=10:continue
   thr=sorted(x[method]for x in test)[0]
   over=[x for x in rows if x[method]>thr]
   tie=[x for x in rows if x[method]==thr]
   spare=3-len(over)
   rec[method].update(above=count(over),limit=thr,tie=len(tie),open=spare,low=count(over)+max(0,spare-len(tie)+count(tie)),high=count(over)+min(spare,count(tie)))
  return rec
 summary={k:stats([u for u in roll if u['stratum']==k]) for k in 'FGS'}
 summary['all']=stats(roll)
 for method in 'TG':
  for key in ('low','high'):
   summary['all'][method][key]=sum(summary[k][method][key]for k in 'FGS')
 path=o/'environment.csv'
 buf=io.StringIO();writer=csv.DictWriter(buf,fieldnames=list(roll[0]),lineterminator='\n');writer.writeheader();writer.writerows(roll)
 content=('\ufeff'+buf.getvalue()).encode('utf-8')
 if path.is_file():assert path.read_bytes()==content
 else:save(path,content)
 return summary
if __name__=='__main__':
 results=verify()
 dump(b/'results.json',results)
 for key,x in results.items():
  print(key,x['auditable'],[(k,x[k]['hits'],x[k]['size'],x[k].get('low'),x[k].get('high'))for k in ('T','G','both','TorG','neither')])
 print('text',results['all']['T']['cases'],'geometry',results['all']['G']['cases'])
