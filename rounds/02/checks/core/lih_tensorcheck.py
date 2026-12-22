from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

from itertools import product,combinations,permutations
import lih_structure as li
V=li.core;reg=range(4);words=list(product(reg,repeat=4));pairs2=list(combinations(reg,2))
directions=((0,2),(1,3),(0,3),(1,2))
def site(i,x):return 4*V[x]+i
def pauli(c):return li.known[li.prod(c)]
def core(w):return pauli([site(i,j)for i,j in enumerate(w)])
def single(A,ij,special=3):
 return pauli([site(i,u)for i,u in zip(A,ij)]+[4*special+i for i in reg if i not in A])
def binary(R,S):return pauli([site(i,u)for i,t in zip((2,3),(R,S))for u in t])
def odd(x,y):return sum(u!=v and u!='I'and v!='I'for u,v in zip(x,y,strict=True))%2
def tests():
 return ([single(A,u)for A in directions for u in product(reg,repeat=2)]+
 [binary(R,S)for R,S in product(pairs2,repeat=2)if 0 in R])

def local():
 names=[core(c)for c in words];T=tests();g=load(r/'lih/fold-2.json')
 assert len(set(T+names))==338 and set(T+names)<=set(li.original)
 assert len(g)==32 and Counter(z for h in g for z in h)==Counter({p:2 for p in li.original})
 for h in g:
  assert len(h)==len(set(h)) and all(not odd(i,j)for i,j in combinations(h,2))
 for (a,p),(b,q) in combinations(zip(words,names),2):
  assert odd(p,q)==sum(x!=y for x,y in zip(a,b))%2
 for z,p in zip(words,names):
  for A in directions:
   for ab in product(reg,repeat=2):
    assert odd(p,single(A,ab))==sum(z[i]!=j for i,j in zip(A,ab))%2
  for R,S in product(pairs2,repeat=2):
   if 0 in R:assert odd(p,binary(R,S))==((z[2]in R)^(z[3]in S))
 # A 4-dimensional totally singular linear subspace of the 8-bit space has 16 points.
 # Grow all such subspaces by one vector at a time, then take all 16 translates.
 allowed={i for i,x in enumerate(words)if sum(v!=0 for v in x)%2==0}
 family={frozenset({0})}
 for _ in range(4):
  nxt=set()
  for group in family:
   for h in allowed-group:
    extra={x^h for x in group}
    if extra<=allowed:nxt.add(frozenset(group|extra))
  family=nxt
 assert len(family)==270
 planes={tuple(sorted(x^h for x in g))for g in family for h in range(256)}
 assert len(planes)==4320
 hit=Counter();locs=[(R,S)for R,S in product(pairs2,repeat=2)if 0 in R]
 for P in sorted(planes):
  assert len(P)==16
  c=[words[i]for i in P]
  assert all(len({z[j]for z in c})==4 for j in reg)
  j=tuple(len({(z[u],z[v])for z in c})for u,v in [*directions,(0,1),(2,3)])
  counts=tuple(sum(all((z[u]==p)==(z[v]==q)for z in c)for p,q in product(reg,repeat=2))for u,v in directions)
  b=sum(all((z[2]in R)==(z[3]in S)for z in c)for R,S in locs)
  if j[-1]==4:name='K';assert j==(16,16,16,16,4,4)and counts==(0,0,0,0)and b==3
  elif j[0]==4:name='L';assert j==(4,4,16,16,16,16)and counts==(4,4,0,0)and b==0
  elif j[2]==4:name='M';assert j==(16,16,4,4,16,16)and counts==(0,0,4,4)and b==0
  else:name='H';assert j==(8,)*6 and counts==(0,)*4 and b==1
  hit[name]+=1
 # Pair images on CD, after composing outputs with the inverse of the first permutation.
 def mask(p):
  return sum(1<<i for i,(R,S)in enumerate(locs)if {p[j]for j in R}==set(S))
 mm=[mask(p)for p in permutations(reg)]
 best=0
 for rows in combinations(mm[1:],5):
  a=mm[0]
  for u in rows:a|=u
  best=max(best,a.bit_count())
 assert best==17
 return dict(planes=dict(hit),six=best,labels=len(T),words=len(names),raw_pairs=256*82+256*255//2)
def checks():
 # Arithmetical parts of the uniform bound. Analytical steps are in 01i.
 assert sum(1 for v in product(reg,repeat=2)if sum(x!=0 for x in v)%2==0)==10
 assert sum(1 for v in product(reg,repeat=4)if sum(x!=0 for x in v)%2==0)==136
 assert max(10/16,136/256)==5/8 and 82/256<3/8
 data=local()
 data['lower']=[16**n+(16**(n-1)+31)//32 for n in range(1,7)]
 print(data,flush=True)
 dump(r/'lih/tensor-checked.json',data)
if __name__=='__main__':checks()
