from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Enumerate product-plane tilings up to coordinate relabeling, k=8."""
from itertools import permutations as perm,combinations as comb,product
P=tuple(perm(range(4)))
I=range(24)
U=(1<<256)-1
def cube(mode,p,q):
 return sum(1<<(64*a+16*b+4*c+d) for a,b,c,d in
    (((x,p[x],y,q[y]),(x,y,p[x],q[y]),(x,y,q[y],p[x]))[mode]for x,y in product(range(4),repeat=2)))
tiles=[{(i,j):cube(k,P[i],P[j])for i,j in product(I,repeat=2)}for k in range(3)]
gs=[sum(1<<(4*i+x) for i,x in enumerate(p))for p in P]
latin=[s for s in comb(I,4)if (gs[s[0]]|gs[s[1]]|gs[s[2]]|gs[s[3]])==65535]
def families(i,fix=False):
 for left in latin:
  if fix and left[0]!=0:continue
  for right0 in latin:
   if fix and right0[0]!=0:continue
   for right in perm(right0):
    if fix and right[0]!=0:continue
    tile=tuple(zip(left,right))
    yield sum(tiles[i][k]for k in tile),tile
def coverage(p):
 # A permutation induces a permutation between the three 2+2 splits.
 return sum(1<<(3*(a-1)+(p[a]^p[0])-1)for a in range(1,4))
cov=list(map(coverage,P))
def targets(L):
 x=y=0
 for a,b in L:x|=cov[a];y|=cov[b]
 return 18-x.bit_count()-y.bit_count()
def solve(available,goal):
 # lexicographically first uncovered point
 by=[[]for i in range(256)]
 for ind,mask in available:
  while mask:
   bit=mask&-mask;mask^=bit
   by[bit.bit_length()-1].append(ind)
 def expand(z,q):
  if not z:yield q;return
  i=(z&-z).bit_length()-1
  for ind in by[i]:
   mask=tiles[0][ind]
   if mask&z==mask:yield from expand(mask^z,(*q,ind))
 return expand(goal,())
def search():
 AC=dict(families(1,True));AD=dict(families(2))
 print('latin',len(latin),'count',len(AC),len(AD))
 hist=Counter();stats=Counter();ex={};seen=set()
 for a,ac in AC.items():
  for b,ad in AD.items():
   if a&b:continue
   stats['disjoint']+=1
   if a|b in seen:continue
   seen.add(a|b)
   available=[(i,m)for i,m in tiles[0].items() if not m&(a|b)]
   if len(available)<8:continue
   stats['large']+=1
   for ab in solve(available,U^a^b):
    loss=targets(ab);hist[loss]+=1
    if loss not in ex:ex[loss]=dict(ab=ab,ac=ac,ad=ad)
    if loss<=2:
     print('hit',loss,ex[loss])
     return dict(first=True,hist=hist,examples=ex)
 stats['distinct']=len(seen)
 print(hist,stats)
 return dict(first=False,hist=hist,stats=stats,examples=ex)
if __name__=='__main__':dump(r/'lih/tiles.json',search())
