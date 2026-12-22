from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Orbit reduction of two Latin projections, followed by a row-overlap cost lower bound."""
from lih_product_bound import G,V,decomp,B,mask
from itertools import product,permutations,combinations
from functools import lru_cache
ID=G[0];idx={p:i for i,p in enumerate(G)}
def change(a,c):
 return tuple(idx[tuple(c[p[a.index(j)]]for j in B)]for p in G)
chg={(i,j):change(i,j)for i,j in product(G,repeat=2)}
Z=[tuple(map(idx.get,d)) for d in decomp([],set())]
def canon(a,b):return tuple(sorted(24*i+j for i,j in zip(a,b)))
def dec(q):return list(zip(*(divmod(i,24)for i in q)))
Latin={canon(a,q)for a,b in product(Z,repeat=2) for q in permutations(b)}
def cells(v,mode):
 s,t=map(G.__getitem__,divmod(v,24))
 if mode==0:return sum(mask(i,s[i],j,t[j])for i,j in product(B,repeat=2))
 if mode==1:return sum(mask(i,j,s[i],t[j])for i,j in product(B,repeat=2))
 return sum(mask(i,j,t[j],s[i]) for i,j in product(B,repeat=2))
grid=[[cells(i,mode)for i in range(576)]for mode in range(3)]
def same(q,a,b,c,d):
 u,v=dec(q)
 return canon(map(chg[a,c].__getitem__,u),map(chg[b,d].__getitem__,v))
def trans(cat):
 for q in sorted(cat):
  if q not in cat:continue
  assert q[0]==0
  u,v=dec(q);stab=[]
  for a,b in product(G,repeat=2):
   for s,t in zip(u,v):
    c=next(i for i in G if not chg[a,i][s])
    d=next(i for i in G if not chg[b,i][t])
    x=same(q,a,b,c,d);cat.discard(x)
    if x==q:stab.append((chg[a,d],chg[b,c]))
  yield q,stab
def canonical(maxbudget=15):
 left={q for q in Latin if q[0]==0}
 right={q:sum(grid[2][i]for i in q)for q in Latin}
 decoded={q:dec(q)for q in Latin}
 for q,stab in trans(left):
  root=sum(grid[1][i]for i in q)
  allowed={u for u,v in right.items()if (root&v).bit_count()<=maxbudget}
  S=set()
  for y in sorted(allowed):
   if y not in allowed:continue
   a,b=decoded[y]
   for i,j in stab:allowed.discard(canon(map(i.__getitem__,a),map(j.__getitem__,b)))
   yield q,y,root|right[y]
if __name__=='__main__':
 census=Counter();data=[]
 for q,y,x in canonical(15):
  d=128-x.bit_count();census[q,d]+=1;data.append([q,y,d,x])
 print('orbits',len(data),'per overlap',Counter(a[2]for a in data),'per base',Counter(a[0]for a in data))
 dump(r/'lih/near-latin.json',data)
