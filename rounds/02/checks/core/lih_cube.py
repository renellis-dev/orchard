from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
import lih_structure as x
from itertools import product,combinations,permutations
from functools import lru_cache
U=range(4);F=x.core
Q=list(product(U,repeat=3))
letters=[[0,4*F[b]+1,4*F[c]+2,4*F[d]+3] for b,c,d in Q]+[[0,13,4*F[c]+2,15]for c in U]+[[0,13,14,4*F[d]+3]for d in U]+[[2,4*F[c]+2,3,4*F[d]+3]for c,d in product(range(1,4),repeat=2)]
A=[x.prod(l)for l in letters]
labels=[x.known[t] for t in A]
def noncomm(j,k):return x.parity(A[j],A[k])
def bits(T):return sum(1<<i for i in T)
def indices(q):
 while q:
  u=q&-q;yield u.bit_length()-1;q-=u
def maxsets():
 links=[bits(j for j in range(81)if i!=j and not noncomm(i,j))for i in range(81)]
 def gen(R,P,N):
  if not P|N:
   yield R
   return
  v=max(indices(P|N),key=lambda i:(links[i]&P).bit_count())
  for t in indices(P&~links[v]):
   yield from gen(R|1<<t,P&links[t],N&links[t])
   P^=1<<t;N|=1<<t
 return [tuple(indices(v))for v in gen(0,2**81-1,0)]
