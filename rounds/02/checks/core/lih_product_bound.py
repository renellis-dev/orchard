from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Independent relaxed certificate. Ignore existence of residual H tiles;
require only that their two projections can have the prescribed support.
Python integers only. Cache by surviving core points. See report 01b.
"""
from itertools import permutations,combinations,product
B=tuple(range(4));G=list(permutations(B));ALL=(1<<256)-1
def mask(a,b,c,d):return 1<<(a+4*b+16*c+64*d)
def vectors(p):return frozenset(enumerate(p))
V=[vectors(p) for p in G]
def decomp(picked,used):
 if len(picked)==4:yield tuple(picked);return
 b=min(set(B)-{q[0] for q in picked})
 for p in G:
  if p[0]==b and not used&vectors(p):yield from decomp(picked+[p],used|vectors(p))
def alphabet():
 Z=list(decomp([],set()))
 assert len(Z)==24
 A={(p,q):sum(mask(i,j,p[i],q[j])for i,j in product(B,repeat=2))for p,q in product(G,repeat=2)}
 D={(p,q):sum(mask(i,j,q[j],p[i])for i,j in product(B,repeat=2))for p,q in product(G,repeat=2)}
 AC=[sum(A[p,q]for p,q in zip(s,t))for s,y in product(Z,repeat=2) if s[0]==y[0]==B for t in permutations(y) if t[0]==B]
 AD=[sum(D[p,q]for p,q in zip(s,t))for s,y in product(Z,repeat=2)for t in permutations(y)]
 assert len(AC)==96 and len(AD)==13824
 return {ALL-a-b for a in AC for b in AD if not a&b}
def label(p):
 return {(frozenset(row),frozenset(p[t]for t in row))for row in combinations(B,2)}
L=[label(p)for p in G];All=set(B)
hset={}
for i,j in product(combinations(B,2),repeat=2):
 a=frozenset(i);b=frozenset(j)
 q=frozenset(product(a,b))|frozenset(product(All-a,All-b))
 hset[q]={(a,b),(frozenset(All-a),frozenset(All-b))}
assert len(hset)==18
def side(ls):
 z=[0]*16
 for t in ls:
  for a,b in V[t]:z[4*a+b]+=1
 hit=set().union(*(L[t] for t in ls))
 if len(ls)==8:
  assert z==[2]*16
 else:
  if set(z)!={1,2}:return
  missing=frozenset(divmod(i,4)for i,v in enumerate(z)if v==1)
  if missing not in hset:return
  hit|=hset[missing]
 assert len(hit)%4==0
 return 9-len(hit)//4
def scan():
 inputs=alphabet()
 candidates=[(sum(mask(i,p[i],j,q[j])for i,j in product(B,repeat=2)),a,b)for a,p in enumerate(G)for b,q in enumerate(G)]
 counts={6:Counter(),8:Counter()};directions={6:Counter(),8:Counter()};sets=Counter();tries=Counter()
 from functools import lru_cache
 @lru_cache(None)
 def single(ls):return side(ls)
 def extend(free,p,q):
  if len(p)in (6,8):
   tries[len(p)]+=1
   a=single(tuple(sorted(p)));b=single(tuple(sorted(q)))
   if a is not None and b is not None:
    counts[len(p)][a+b]+=1;directions[len(p)][f'{9-a}_{9-b}']+=1
  if len(p)==8:return
  while free and len(free)+len(p)>=(6 if len(p)<6 else 8):
   t,a,b=free.pop()
   expand=[(v,i,j) for v,i,j in free if not t&v]
   extend(expand,p+(a,),q+(b,))
 for left in inputs:
  options=[h for h in candidates if h[0]&left==h[0]]
  sets[len(options)]+=1;extend(options,(),())
 assert len(inputs)==5013
 print(counts,tries)
 for k in (6,8):
  assert min(counts[k])==4 and max(max(map(int,u.split('_'))) for u in directions[k])=={6:7,8:8}[k]
 return dict(sizes=sets,examined=tries,loss=counts,directions=directions)
if __name__=='__main__':dump(r/'lih/product-relaxation.json',scan())
