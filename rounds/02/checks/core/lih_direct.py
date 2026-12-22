from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
"""Second implementation. No graph-isomorphism reduction, no floating point.
Derive the three surviving counts from arithmetical conditions. Two projected
coordinates are allowed at most one uncovered bipartition target in total.
"""
from itertools import permutations,combinations,combinations_with_replacement,product
if not __debug__:raise RuntimeError('use Python without -O')
def counts():
 ans=[]
 for k,l,u,t in product(range(17),repeat=4):
  if k+l+u+t!=16 or min(l,u)<4:continue
  if 6*k+2*t<36:continue # at least one direction has full pair-coverage
  if any((z+t)%2 for z in [k,l,u]):continue
  if t==0 and k%4:continue
  ans.append((k,l,u,t))
 return ans
def half(x):
 return frozenset(x)if 0 in x else frozenset(set(range(4))-set(x))
def rows(k):
 # Decompose the prescribed 4x4 counts via row multisets, no sorted clique generation.
 # P groups are ordered lexicographically by their first, then subsequent images.
 target=lambda i:sorted(list(range(4))+([0,1,2,3] if k==8 else ([0,1] if i<2 else [2,3])))
 initial=tuple((v,) for v in target(0))
 def extend(grid,i):
  if i==3:
   z=tuple(col+(6-sum(col),)for col in grid)
   if sorted(x[3] for x in z)==target(3):yield z
   return
  left=Counter(target(i))
  partial=[]
  def attach(j):
   if j==k:
    yield from extend(tuple(partial),i+1);return
   for v in range(4):
    if left[v] and v not in grid[j] and (j==0 or grid[j]!=grid[j-1] or v>=partial[-1][-1]):
     left[v]-=1;partial.append(grid[j]+(v,))
     yield from attach(j+1)
     partial.pop();left[v]+=1
  yield from attach(0)
 yield from extend(initial,1)
def incidence(seq):
 signed=set()
 for p in seq:
  for a,b in combinations(range(4),2):signed.add(((a,b),tuple(sorted((p[a],p[b])))))
 if len(seq)==6:signed.update({((0,1),(2,3)),((2,3),(0,1))})
 # Cross-check the 4-to-1 implication here including both row and column swaps.
 covered={(half(a),half(b))for a,b in signed}
 assert len(signed)==4*len(covered)
 return 9-len(covered)
def can_pair(A,B):
 # For each A map choose a distinct B map, forbidding duplicate core words.
 k=len(A)
 def collide(p,q):return any(a==b for a,b in zip(p,q))
 lookup=[sum(1<<j for j,q in enumerate(B) if not collide(p,q)) for p in B]
 near=[[j for j,q in enumerate(A) if j<i and collide(p,q)]for i,p in enumerate(A)]
 chosen=[]
 def assign(i,available):
  if not available:return tuple(chosen)
  ok=available
  for j in near[i]:ok &=lookup[chosen[j]]
  while ok:
   v=ok&-ok;ok-=v
   chosen.append(v.bit_length()-1)
   continuation=assign(i+1,available-v)
   if continuation:return continuation
   chosen.pop()
  return None
 return assign(0,(1<<k)-1)
def test(k):
 choices=list(rows(k))
 assert len(choices)==len(set(choices))
 label=[incidence(q) for q in choices]
 tested=Counter();positive=None
 for i,(x,u) in enumerate(zip(choices,label)):
  if u>2:continue
  for y,v in zip(choices[:i+1],label[:i+1]):
   if u+v>2 or (u+v==2 and positive):continue
   z=can_pair(x,y)
   if u+v<=1:
    assert z is None
    tested[u+v]+=1
   elif z:positive=(x,[y[j] for j in z])
 assert positive
 # This example packs the two P projections. It is not a full coloring.
 packed=[a+b for p,q in zip(*positive) for a,b in product([(i,p[i])for i in range(4)],[(j,q[j])for j in range(4)])]
 assert len(set(packed))==k*16
 print(k,dict(Counter(label)),dict(tested))
 return dict(k=k,N=len(choices),distribution=dict(Counter(label)),examined=dict(tested),relaxation_pass_two_holes=positive)
if __name__=='__main__':
 values=counts();print('admissible',values)
 assert set(values)=={(6,4,4,2),(8,4,4,0)}
 dump(r/'lih/packing.json',dict(types=values,validation=[test(k)for k in [6,8]]))
