from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Plain-integer witness check. No optimizer and no import from weekend.py."""
folder=r/'feedback'
def constraints(z,plan):
 assert len(plan)==8
 ids=[j for row in plan for j in row]
 if len(set(ids))<len(ids):return False
 for row in plan:
  if sum(j<=18 for j in row)>4 or sum(j>18 for j in row)>6:return False
  if any(len({z[key][j-1]for j in row})<len(row) for key in ('cohort','instructor')):return False
 return True
def score(z,plan):
 return sum(z['weights'][j-1][slot] for slot,row in enumerate(plan)for j in row)
def verify(z):
 plan=z['feasible']['row_indices_by_slot'];du=z['dual']
 assert sorted(sum(plan,[]))==list(range(1,51)) and constraints(z,plan)
 best=score(z,plan)
 a=du['a'];multipliers=dict(zip(map(tuple,du['rows']),du['y'],strict=True))
 assert len(a)==50 and len(multipliers)==len(du['y']) and all(type(x)==int for x in a+du['y'])
 assert type(du['scale'])==int and du['scale']>0
 for (typ,code,t),y in multipliers.items():
  assert 1<=t<=8 and typ in ('cohort','instructor','room') and y>=0
  if typ=='room':assert code in [0,1]
 def cap(key):
  typ,code,t=key
  if typ=='room':return 6 if code else 4
  return 1
 for j in range(50):
  for s in range(8):
   y=a[j]
   for typ,code in [('room',int(j>=18)),('instructor',z['instructor'][j]),('cohort',z['cohort'][j])]:
    y+=multipliers.get((typ,code,s+1),0)
   assert y>=du['scale']*z['weights'][j][s]
 ub=sum(a)+sum(cap(key)*y for key,y in multipliers.items())
 assert ub//du['scale']==best==442926
 old=z['table4']['row_indices_by_slot']
 assert sorted(sum(old,[]))==list(range(1,51)) and constraints(z,old)
 table5=[2962,5879,7722,8880,7515,2179,6952,9373,7387,8525,3730,712,5760,7298,6831,7287,6010,5606,2123,1076,4975,9625,8067,5120,3902,8811,3621,7110,7330,5056,7276,5493,9074,915,8854,7521,5120,6602,1399,1329,3788,8114,2891,831,4908,2461,9470,3100,5439,5587]
 flat=[(j,t+1,z['weights'][j-1][t],v)for (j,t),v in zip([(j,t)for t,row in enumerate(old)for j in row],table5,strict=True) if z['weights'][j-1][t]!=v]
 out=[]
 for case in z['table10']:
  partial=case['row_indices_by_slot'];miss=sorted(set(range(1,51))-set(sum(partial,[])))
  assert len(sum(partial,[]))==47 and miss==[3,6,8] and constraints(z,partial)
  for slots in itertools.product(range(8),repeat=3):
   trial=[row[:] for row in partial]
   for t,j in zip(slots,miss):trial[t].append(j)
   if constraints(z,trial):out.append(dict(slot5=next(t+1 for t,row in enumerate(partial)if 5 in row),missing_slots=[x+1 for x in slots],score=score(z,trial)))
 lo=min(v['score']for v in out);hi=max(v['score']for v in out);gap=min(abs(v['score']-z['table9'])for v in out)
 assert (len(out),lo,hi,gap)==(40,294488,311933,91)
 assert gap*2>51
 return dict(score=best,dual_total=ub,scale=du['scale'],nonzero_prices=sum(y>0 for y in multipliers.values()),table4=score(z,old),table5_sum=sum(table5),
   table5_mismatches_job_slot_3_5=flat,completions=out,lo=lo,hi=hi,min_error=gap,rounding_guarantee_min_relative_gain=(best-25)/(hi+25)-1)
if __name__=='__main__':
 v=verify(load(folder/'V037.json'));print({k:t for k,t in v.items() if k!='completions'})
 dump(folder/'V037-check.json',v)
