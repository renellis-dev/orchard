from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Near covers. First identify all possible AB and CD projection multisets;
then combine them with an overlap budget, before the two other families."""
from lih_latin import grid
from lih_near import build
from itertools import permutations,combinations,product,combinations_with_replacement
from functools import lru_cache
@lru_cache(None)
def subflat(z):
 if not z:return True
 b=(z&-z).bit_length()-1;z&=z-1
 S={0}
 while z:
  h=b^((z&-z).bit_length()-1);z&=z-1
  if h in S:continue
  S|={v^h for v in S}
  if len(S)>8 or any(((v|(v>>1))&85).bit_count()%2 for v in S):return False
 return True
def pool(zs,ps,zsd,psd,G,F,limit=8,filter8=True):
 def extend(i,x,y,T):
  if i==len(F):yield x,y,T;return
  for a in F[i]:
   hit=x&a
   if filter8 and (y&hit or not subflat(y|hit)):continue
   if (x|a).bit_count()<(i+len(ps)+1)*16-limit:continue
   yield from extend(i+1,x|a,y|hit,T+(a,))
 pc=[grid[0][a*24+b]for a,b in zip(ps,psd)]
 x=y=0
 for i,t in enumerate(pc):
  h=x&t
  if filter8 and (y&h or not subflat(y|h)):return
  y|=h;x|=t
  if x.bit_count()<(i+1)*16-limit:return
 yield from extend(0,x,y,tuple(pc))
def Hsets():
 G=defaultdict(list)
 for h,u,v in build()[1]:G[u.bit_length()-1,v.bit_length()-1].append(h)
 assert len(G)==324 and all(len(s)==8 for s in G.values())
 return G
def grids(sides,G,limit=8,filter8=True):
 for i,(zs,ps,_)in enumerate(sides):
  for j,(zd,pd,_)in enumerate(sides[:i+1]):
   for u in sorted(set(permutations(zd))):
    F=[G[x,y]for x,y in zip(zs,u)]
    for v in sorted(set(permutations(pd))):
     yield from pool(zs,ps,u,v,G,F,limit,filter8)
def main():
 G=Hsets()
 data=load(r/'lih/ab-projections.json')
 digest={}
 for key,A in data.items():
  count=Counter();unique={}
  for x,y,T in grids(A,G):
   d=16*len(T)-x.bit_count()
   count[d]+=1;unique.setdefault((x,y),T)
  digest[key]=dict(prefix=count,unique=len(unique))
  print(key,count,len(unique),len(subflat.cache_info().__repr__()),time.monotonic()-start)
 dump(r/'lih/ab-pairs.json',digest)
if __name__=='__main__':start=time.monotonic();main()
