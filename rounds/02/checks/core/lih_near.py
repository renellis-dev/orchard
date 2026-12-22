from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""At 8 missing core terms, test the normalized Latin/Latin case by enumeration.
Requirements are oriented 2+2 equalities. Ignore conflicts among external vertices.
"""
from lih_latin import grid,mask,canonical
from lih_mix import buildH
from itertools import combinations,product
U=list(combinations(range(4),2))
def tags(T,off):
 W=[(j>>off&3,j>>(off+2)&3)for j in range(256)if T>>j&1]
 return sum(1<<(i*6+j)for i,R in enumerate(U[:3])for j,C in enumerate(U)if all((x in R)==(y in C)for x,y in W))
def build():
 P=[(t,tags(t,0),tags(t,4))for t in grid[0]]
 H=[]
 for v in buildH().values():
  t=sum(mask(i>>6,(i>>4)&3,(i>>2)&3,i&3)for i in range(256) if (v>>i)&1)
  H.append((t,tags(t,0),tags(t,4)))
 assert all(l.bit_count()==r.bit_count()==3 for v,l,r in P)and all(l.bit_count()==r.bit_count()==1 for v,l,r in H)
 return P,H
def search(data,limit,P,H):
 Hx=[[t for t in H if t[side]==1<<i]for side in (1,2)for i in range(18)]
 stats=Counter();proof=[];calls=[0]*9
 def fill(used,u,v,t,spent,hsol):
  calls[8-t]+=1
  if not t:return ([]if not (u|v)else None)
  cand=H
  if u.bit_count()==t:cand=Hx[(u&-u).bit_length()-1]
  elif v.bit_count()==t:cand=Hx[18+(v&-v).bit_length()-1]
  for y,a,b in cand:
   if v.bit_count()==t and not b&v:continue
   if u.bit_count()==t and not a&u:continue
   c=(used&y).bit_count()
   if c+spent>limit:continue
   found=fill(used|y,u&~a,v&~b,t-1,spent+c,hsol)
   if found is not None:return [y]+found
  return None
 def go(pool,j,used,spent,u,v,n,T):
  calls[n]+=1
  if n>=5 and max(u.bit_count(),v.bit_count())<=8-n:
   stats['test'+str(8-n)]+=1
   add=fill(used,u,v,8-n,spent,[])
   if add is not None:return T+add
  if n==8:return
  k=max(5-n,(max(u.bit_count(),v.bit_count())-(8-n)+1)//2,1)
  while j<len(pool):
   base,y,a,b=pool[j];j+=1
   if base*k+spent>limit:break
   c=(y&used).bit_count()
   if spent+c>limit:continue
   uu=u&~a;vv=v&~b
   if max(uu.bit_count(),vv.bit_count())>3*(7-n):continue
   zz=go(pool,j,used|y,spent+c,uu,vv,n+1,T+[y])
   if zz:return zz
 for i,(x,y,d,used)in enumerate(data):
  if d>limit:continue
  stats['cases']+=1
  cands=sorted(((p&used).bit_count(),p,l,h)for p,l,h in P if d+(p&used).bit_count()<=limit)
  if len(cands)<5 or d+sum(e[0]for e in cands[:5])>limit:continue
  stats['survive']+=1
  adds=go(cands,0,used,d,(1<<18)-1,(1<<18)-1,0,[])
  if adds:
   proof.append((x,y,d,used,adds));print('FOUND',i,x,y,d,'seconds',time.monotonic()-start);break
 return dict(limit=limit,calls=calls,stats=stats,solutions=proof)
if __name__=='__main__':
 start=time.monotonic()
 P,H=build();print('built',time.monotonic()-start)
 threshold=int(sys.argv[1])if len(sys.argv)>1 else 8
 data=load(r/'lih/near-latin.json');v=search(data,threshold,P,H);print(v['stats'],v['calls'],time.monotonic()-start)
 dump(r/f'lih/near-{threshold}.json',v)
