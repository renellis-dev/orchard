from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Integer row-error sensitivity and small edit distance for V037."""
from weekend_verify import constraints,score
from fractions import Fraction
D=r/'feedback'
def locations(v):return {j:t for t,row in enumerate(v) for j in row}
def solve(z):
 p=z['weights'];cand=z['feasible']['row_indices_by_slot'];at=locations(cand)
 partials=[b['row_indices_by_slot']for b in z['table10']]
 missing=[3,6,8]
 def extend(partial,i):
  if i==len(missing):
   yield partial
   return
  for s in range(8):
   cp=[v[:] for v in partial];cp[s].append(missing[i])
   if constraints(z,cp):yield from extend(cp,i+1)
 allfills=[a for v in partials for a in extend(v,0)]
 assert len(allfills)==40
 def worst(rows=(),budget=0):
  candidates=[]
  for ind,f in enumerate(allfills):
   old=locations(f)
   difference=[(2*(p[j-1][at[j]]-p[j-1][old[j]])-2,j)for j in range(1,51)if at[j]!=old[j]]
   delta=sorted([(v+20000,j)for v,j in difference if j not in rows],reverse=True)
   chosen=[j for _,j in delta[:budget]]
   margin=sum(-20000 if j in rows or j in chosen else v for v,j in difference)
   candidates.append((margin,ind,chosen))
  v,i,chosen=min(candidates)
  return dict(margin_over_20000=v,completion=locations(allfills[i]),targeted=sorted(list(rows)+chosen))
 cases=[worst(budget=k)for k in range(0,20)]
 pivot=next(i for i,v in enumerate(cases)if v['margin_over_20000']<=0)
 special=[5,8,9,12,16]
 # Independent DP over the number of corruptions to check sorted losses.
 for k in range(pivot+1):
  outcomes=[]
  for day in allfills:
   a=[0]*(k+1)
   for j,t in locations(day).items():
    if t==at[j]:continue
    good=2*(p[j-1][at[j]]-p[j-1][t])-2
    a=[a[0]+good]+[min(a[i]+good,a[i-1]-20000)for i in range(1,k+1)]
   outcomes.append(a[-1])
  assert min(outcomes)==cases[k]['margin_over_20000']
 assert all(1<=v<9999 for row in p for v in row)
 # Enumerate at most one moved visible row, reassigning all 3 unreported times from scratch.
 close=[];best=10**9;trials=0
 for i,partial in enumerate(partials):
  for j,s in locations(partial).items():
   for h in range(8):
    if h==s:continue
    edit=[v[:]for v in partial];edit[s].remove(j);edit[h].append(j)
    if not constraints(z,edit):continue
    for f in extend(edit,0):
     target=score(z,f);trials+=1;gap=abs(target-z['table9'])
     best=min(best,gap)
     if 2*gap<=51:close.append(dict(swap=i,visible_move=[j,s+1,h+1],missing=[locations(f)[j]+1 for j in missing],score=target))
 q=dict(scale=20000,slot_base=0,first_row_budget=pivot,worst=cases[:pivot+1],special=worst(special),move_check=dict(scale=10000,slot_base=1,feasible=trials,smallest_gap=best,within_rounding=close))
 print('worst',[a['margin_over_20000']/20000 for a in q['worst']],'special',q['special']['margin_over_20000']/20000)
 print('moved',trials,best,len(close),close[:3]);print('exact',[d for d in close if d['score']==z['table9']][:5])
 return q
if __name__=='__main__':dump(D/'V037-stress.json',solve(load(D/'V037.json')))
