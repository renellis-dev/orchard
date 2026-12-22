from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Feasible projected coverage by P and H on one side under a fixed multiplicity matrix."""
from lih_tiles import P,gs,comb,product
from itertools import combinations_with_replacement as multisets
hs=sorted({sum(1<<(4*x+y) for x,y in product(range(4),repeat=2)if ((x in (0,a))^(y in (0,b)))==sgn) for a,b,sgn in product([1,2,3],[1,2,3],[0,1])})
def times(q):
 return sum(sum(1<<(4*i) for i in range(16) if u>>i&1)for u in q)
def images(h):
 return {(a,b)for a,b in product(comb(range(4),2),repeat=2) if all((x in a)==(y in b)for x,y in product(range(4),repeat=2)if h>>(4*x+y)&1)}
cov={u:images(u)for u in hs+gs}
def test():
 admit={};count=Counter();ex=None;ok=0
 for h in multisets(hs,4):
  hits=set.union(*(cov[u]for u in h))
  if len(hits)!=8:continue
  sig=times(h)
  if any((sig>>(4*i))&1 for i in range(16)):continue
  admit.setdefault(sig,[]).append((h,hits))
 for p in comb(gs,4):
  a=sum(4<<(4*i)for i in range(16))-2*times(p)
  if a not in admit:continue
  v=set.union(*(cov[u]for u in p))
  for h,l in admit[a]:
   assert all(sum(u>>i&1 for u in h)+2*sum(u>>i&1 for u in p)==4 for i in range(16))
   count[len(v|l)]+=1
   if len(v|l)==32:
    ex=(p,h);ok+=1
    q=[next(iter(cov[u]))for u in h]
    t=[[(x[0]^x[1])for x in side] for side in zip(*q)]
    # each direction is the XOR of either half, invariant when that half is complemented
    assert all(sorted(Counter(row).values())==[2,2]for row in t)
    assert len(set(zip(*t)))==4

 print('admit',len(admit),'count',count,'success',ok,ex)
 assert ok==144
 return dict(distribution=count,success=ok,example=ex,property="All successful 4-H rows induce distinct 2+2 partitions on the two coordinates.")
if __name__=='__main__':dump(r/'lih/projection.json',test())
