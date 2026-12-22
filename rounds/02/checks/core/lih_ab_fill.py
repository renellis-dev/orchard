from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""All completions when the 8-fold duplicate set must be contained in a compatible affine 3-flat."""
from lih_ab import *
extras=grid[1]+grid[2]
@lru_cache(None)
def origins():
 return [t for t in range(256) if ((t|t>>1)&85).bit_count()%2==0]
def covers(pts):
 if not pts:return (1<<256)-1
 base=(pts&-pts).bit_length()-1
 return sum(1<<(base^h)for h in origins())
cells=[sum(1<<j for j in range(256) if ((j>>(2*a))%4==i)==((j>>(2*b))%4==k))for a,b in combinations(range(4),2)for i,k in product(range(4),repeat=2)]
@lru_cache(None)
def single(t):
 return sum(1<<i for i,v in enumerate(cells)if not (t&~v))
def finish(L,repeat,summ):
 assert repeat.bit_count() in (0,8)
 cover=0
 for j in L:cover|=single(j&~repeat)
 miss=96-cover.bit_count()
 summ[miss]+=1
 if miss:return False
 spots=[u for u in range(256)if repeat>>u&1]
 opts=[[i for i,v in enumerate(L)if v>>x&1] for x in spots]
 for label in product(*opts):
  tr=list(L)
  for x,i in zip(spots,label):tr[i]^=1<<x
  v=0
  for t in tr:v|=single(t)
  if v.bit_count()==96:return True
 return False
def attempt(x,y,T,summ,callback=finish):
 rem=16-len(T);budget=8-y.bit_count()
 def choose(z,u,t,pool,need,h):
  if not need:return t
  if len(pool)<need:return
  j=0
  while j<=len(pool)-need:
   count,i=pool[j]
   if count*need>h:break
   j+=1
   b=extras[i];v=b&z
   assert v.bit_count()==count and not v&u and subflat(u|v)
   if need==1:
    if callback(T+tuple(extras[k]for k in t+[i]),u|v,summ):return t+[i]
    continue
   z0=z|b;u0=u|v
   h0=h-count
   p0=[]
   for w,k in pool[j:]:
    if w>h0:break
    q=extras[k]&z0;size=q.bit_count()
    if size<=h0 and not q&u0 and subflat(q|u0):p0.append((size,k))
   val=choose(z0,u0,t+[i],sorted(p0),need-1,h0)
   if val:return val
 cand=[]
 for i,b in enumerate(extras):
  v=x&b;z=v.bit_count()
  if z<=budget and not v&y and subflat(y|v):cand.append((z,i))
 w=sorted(cand)
 if len(w)<rem or sum(c[0]for c in w[:rem])>budget:return 'cost',None
 return 'tested',choose(x,y,[],w,rem,budget)
def calculate(cases):
 G=Hsets();out={}
 for key,sides in cases.items():
  bucket=Counter();matches=[];summ=Counter()
  for x,y,T in grids(sides,G):
   why,Y=attempt(x,y,T,summ);bucket[why]+=1
   if Y:
    matches.append([T,Y]);print('found',key, Y);break
  print(key,bucket,summ,len(matches));out[key]=dict(census=bucket,relaxed_missing=summ,found=matches)
 return out
if __name__=='__main__':
 if len(sys.argv)>1:
  for k in sys.argv[1:]:
   dump(r/f'lih/ab-filled-{k}.json',calculate({k:load(r/f'lih/ab-projections-{k}.json')}))
 else:dump(r/'lih/ab-filled.json',calculate(load(r/'lih/ab-projections.json')))
