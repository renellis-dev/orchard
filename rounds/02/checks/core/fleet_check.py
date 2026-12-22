from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
# No import from the DP. Enumerate canonical unordered partitions into five nonempty sets.
# Fleet constraints are checked by sorting loads, without fixing a prior assignment to vehicles.
from itertools import combinations,permutations
from decimal import Decimal
d=load(r/'discovery/N069.json')
if '--tables-only' not in sys.argv:assert sha(m/'papers/N069/paper.pdf')==d['sha']
dist=[[int(Decimal(str(u))*10) for u in row] for row in d['matrix_km']]
limits=sorted(d['limits']);orders=d['demands']
assert sum(orders)>4*max(limits) and sum(sorted(orders[1:])[:4])>max(limits)
def check_one(path):
 # Each directed leg is literal, no reverse assumptions.
 ends=(0,)+tuple(path)+(0,)
 a=[dist[i][j] for i,j in zip(ends,ends[1:])]
 b=[dist[j][i] for i,j in zip(ends,ends[1:])]
 return sum(a),sum(a) if a==b else 10**8
def check_plan(s):
 assert sorted(sum(s['routes'],[]))==list(range(1,14))
 values=[check_one(t) for t in s['routes']]
 assert sum(x for x,y in values)==s['score']
 assert all(sum(orders[i]for i in t)<=c for t,c in zip(s['routes'],d['limits']))
 return sum(y for x,y in values)
def main():
 best=[10**8]*2;cnt=[0]*2;total=0
 pots=defaultdict(list)
 for k in [1,2,3]:
  for pack in combinations(range(1,14),k):
   load_k=sum(orders[t] for t in pack)
   if load_k>32:continue
   lens=list(zip(*(check_one(way)for way in permutations(pack))))
   pots[pack[0]].append((frozenset(pack),load_k,min(lens[0]),min(lens[1])))
 def rec(rem,loads,L,A):
  nonlocal total
  n=5-len(loads)
  if not (n<=len(rem)<=3*n):return
  if n==0:
   if any(a>b for a,b in zip(sorted(loads),limits)):return
   total+=1
   for i,z in enumerate([L,A]):
    if z<best[i]:best[i]=z;cnt[i]=0
    if z==best[i]:cnt[i]+=1
   return
  for pack,wt,x,y in pots[min(rem)]:
   if pack<=rem:rec(rem-pack,loads+[wt],L+x,A+y)
 rec(set(range(1,14)),[],0,0)
 assert check_plan(d['baseline_tenths'])==10740
 assert check_plan(d['variants_tenths']['avoid'])==best[1]==10540
 check_plan(d['variants_tenths']['literal'])
 assert d['variants_tenths']['literal']['score']==best[0]==10490
 out=dict(feasible_unordered_partitions=total,lit_avoid_tenths=best,num_min_partitions=cnt)
 print(out);dump(r/'discovery/N069-check.json',out)
if __name__=='__main__':main()
