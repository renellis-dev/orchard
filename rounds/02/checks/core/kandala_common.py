from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Emit all 23 common menus and explicit rational allocations, with two independent cost bounds."""
from fractions import Fraction as F
from itertools import combinations,product
from kandala_box_check import scaled_root
folder=r/'kandala'
def compute():
 q=load(folder/'box-check.json')
 W=[load(folder/k)for k in ['global.json','root-box.json']]
 B=W[0]['bases'];assert B==W[1]['bases']
 f=load(folder/'terms.json')['items']['6']['coefficients_millionths']
 allb=list(map(''.join,product('XYZ',repeat=6)))
 assert set(B)<=set(allb)
 def mat(b):return [t for t,P in enumerate(f)if all(a==x or a=='I' for a,x in zip(P,b))]
 A={b:mat(b)for b in allb}
 eps=10**25
 c=[abs(F(x,10**6))for x in f.values()]
 def rates(B,h):
  coverage=[F(0)]*len(f)
  for b,k in zip(B,h,strict=True):
   for a in A[b]:coverage[a]+=k
  return coverage
 def values(cov):
  val=sum(x*x/v for v,x in zip(cov,c))
  grad=[x*x/v**2 for v,x in zip(cov,c)]
  # tangent bound f(p)-grad max+ grad.p
  maxg=max(sum(grad[i]for i in A[b])for b in allb)
  L=sum(scaled_root(x*eps,1/v)for v,x in zip(cov,c))
  d=[-scaled_root(-x*eps,1/v**3)for v,x in zip(cov,c)]
  g=max(sum(d[i]for i in A[b])for b in allb)
  return dict(variance=float(val),envelope=float(L/eps),var_gap_ceiling_1e25=math.ceil((maxg-val)*eps),
              env_gap_ceiling_1e25=len(c)+math.ceil(F(g-L,2)),var_floor_1e15=math.floor(val*10**15),env_floor_1e15=L//10**10)
 wts=[[F(t,d['denom']) for t in d['counts']]for d in W]
 P=[rates(B,t)for t in wts]
 costs=[values(p)for p in P]
 assert costs[0]['var_gap_ceiling_1e25']<10**12 and costs[1]['env_gap_ceiling_1e25']<10**12
 # Alternate vertex generation, using pairwise X/Z cells directly.
 rows=[]
 for i,j in combinations([0,2,3,5],2):
  for a,b in product('XZ',repeat=2):
   rows.append([int(x[i]==a and x[j]==b)for x in B[36:]])
 def vertex(S,modes=(0,1)):
  keep=[i for i in range(16)if i not in S]
  M=[[F(L[j])for j in keep]+[sum(L[i]*t[i+36]for i in range(16))for t in (wts[k]for k in modes)]for L in rows]
  n=len(keep)
  for i in range(n):
   k=next(k for k in range(i,len(M))if M[k][i])
   M[i],M[k]=M[k],M[i]
   M[i]=[a/M[i][i]for a in M[i]]
   for j in range(len(M)):
    if j!=i and M[j][i]:M[j]=[a-M[j][i]*b for a,b in zip(M[j],M[i])]
  assert not any(any(row)for row in M[n:])
  subset=B[:36]+[B[i+36]for i in keep]
  out=dict(omit=S,bases=subset)
  assert n in (10,11)and len(subset)==36+n
  for u,k in enumerate(modes):
   tag=['variance','envelope'][k]
   h=wts[k][:36]+[row[n+u]for row in M[:n]]
   assert min(h)>0 and sum(h)==1 and rates(subset,h)==P[k]
   den=math.lcm(*(q.denominator for q in h))
   out[tag]=dict(denominator=den,numerators=[int(v*den)for v in h])
  return out
 menus=[vertex(s)for s in q['common_zeros']]
 assert len(menus)==len({tuple(m['bases'])for m in menus})==23
 print(costs)
 print('first',menus[0]['omit'],menus[0]['bases'][36:])
 special=[[vertex(s['zeros'],[j])for s in q[tag]['special']]for j,tag in enumerate(['variance','rms'])]
 assert list(map(len,special))==[6,4]
 return dict(printed_table_only=True,costs=costs,menus=menus,variance46=special[0],envelope46=special[1])
if __name__=='__main__':dump(folder/'menus.json',compute())
