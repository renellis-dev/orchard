from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Reciprocity and strict ranks in the 14-factor matrix, not a ranking of locations."""
from eco_box import *
here=r/'environment'
s=load(here/'print.json')['P24']
a=[[F(t)for t in v]for v in s['A']]
assert s['doi']=='10.1016/j.heliyon.2023.e13966'
labels='LD DD LULC Sl Cu TPI TWI Rf Ge Rn FIS TT SP GST'.split()
n=14;ix=range(n);target=list(map(F,s['weights']))
order=sorted(ix,key=lambda j:-target[j])
assert all(target[i]-target[j]>F(1,10000)for i,j in zip(order,order[1:]))
def literal(M):return [sum(x/d for x,d in zip(row,map(sum,trans(M))))/n for row in M]
def key(i,j):return labels[i]+'/'+labels[j]
def margin(i,j,pair,t=F(1),rad=F(1,200)):
 # u=A[4][13],v=A[13][4]. If u<=t,v>=1/t then bound Cu-Rn.
 # Opposite signs for GST-LD. Optimize each column separately, dropping reciprocity elsewhere.
 M=[q[:]for q in a];M[4][13]=t;M[13][4]=1/t
 upper=[]
 for k,col in enumerate(trans(M)):
  lo=[v-rad if h!=k and {k,h}!={4,13}else v for h,v in enumerate(col)]
  hi=[v+rad if h!=k and {k,h}!={4,13}else v for h,v in enumerate(col)]
  assert min(lo)>0
  z0=hi[i]-lo[j]
  # At the column in which the free reciprocal term only enters the denominator,
  # the maximizing numerator is nonnegative. Increasing that term can only lower the bound.
  if k==i:assert z0>=0 and {4,13}==set(pair)
  den=hi[i]+lo[j]+sum((lo[h]if z0>=0 else hi[h])for h in ix if h not in (i,j))
  upper.append(z0/den)
 return sum(upper)/n,upper
def facts(t=F(1),rad=F(1,200)):
 x1,m1=margin(4,9,(4,13),t,rad);x2,m2=margin(13,0,(13,4),t,rad)
 return dict(t=str(t),rad=str(rad),upper=[float(x1),float(x2)],exact=[str(x1),str(x2)],summands=[list(map(str,q))for q in (m1,m2)])
scale=tuple([F(1,t)for t in range(9,1,-1)]+[F(t)for t in range(1,10)])
lcm=2520
def build():
 M=[row[:]for row in a]
 for i in ix:
  for j in ix:
   v=[q for q in scale if abs(q-a[i][j])<=F(1,200)]
   assert len(v)==1
   M[i][j]=v[0]
 assert [(i,j)for i,j in itertools.combinations(ix,2)if M[i][j]*M[j][i]!=1]==[(4,13)]
 return M
def ordered(M):
 sums=list(map(sum,zip(*M)))
 den=math.prod(sums)
 h=[den//x for x in sums]
 return [sum(t*u for t,u in zip(row,h))for row in M]
def consistent(M,U):
 # Check the reported-style mean ratio using the column-row weights and also true Perron CR.
 r=[dot(x,U)for x in M]
 lam=sum(F(x,w*lcm)for x,w in zip(r,U))/n
 # Positive test vector can be arbitrary. Generate by integer power iteration.
 v=U
 for _ in range(10):v=[dot(q,v)for q in M]
 bounds_=[F(dot(q,v),w*lcm)for q,w in zip(M,v)]
 return tuple((s0-n)/(n-1)/F('1.57')for s0 in (lam,min(bounds_),max(bounds_)))
def exact(x):
 assert x.denominator==1
 return x.numerator
def enum():
 M0=build();M=[[exact(t*lcm)for t in q]for q in M0]
 def setpair(i,j,q):M[i][j]=exact(lcm*q);M[j][i]=exact(lcm/q)
 out=[];base=[];total=0
 for u in scale:
  setpair(4,13,u)
  v=ordered(M)
  assert any(v[i]<=v[j]for i,j in zip(order,order[1:]))
  base.append(dict(first=str(u),ties=sum(v[i]==v[j]for i,j in itertools.combinations(order,2)),loss=sum(v[i]<v[j]for i,j in itertools.combinations(order,2))))
  for i,j in itertools.combinations(ix,2):
   if (i,j)==(4,13):continue
   for q in scale:
    h=M0[i][j]
    if q==h:continue
    setpair(i,j,q);total+=1
    v=ordered(M)
    if all(v[p]>v[g]for p,g in zip(order,order[1:])):
     cr,lo,hi=consistent(M,v)
     assert hi<F(1,10)or lo>F(1,10)
     out.append(dict(first=str(u),other=key(i,j),old=str(h),new=str(q),mult=str(max(h/q,q/h)),cr=float(cr),perronCR_lower=float(lo),perronCR_upper=float(hi),pass_mean=cr<F(1,10),pass_EV=hi<F(1,10),pass_both=bool(max(cr,hi)<F(1,10))))
   setpair(i,j,M0[i][j])
 assert total==24480
 best=min(F(q['mult'])for q in out)
 return dict(total=total,baseline=base,preserve=len(out),pass_ev=sum(x['pass_EV']for x in out),pass_mean=sum(x['pass_mean']for x in out),safe=sum(x['pass_both']for x in out),min_multiplier=str(best),nearest=[x for x in out if F(x['mult'])==best],rows=out)
def main():
 assert all(abs(t-g)<=F(1,20000)for t,g in zip(literal(a),target))
 assert all(abs(cell/sum(col)-F(s['normal'][i][j]))<=F(1,200)for j,col in enumerate(trans(a))for i,cell in enumerate(col))
 d=facts();assert max(map(F,d['exact']))<0
 d2=facts(F(9,10));assert max(map(F,d2['exact']))<0
 w=build();w[4][13]=F(11,20);w[13][4]=F(20,11)
 u=literal(w)
 assert all(w[i][j]*w[j][i]==1 for i in ix for j in ix)
 assert [(i,j)for i,j in itertools.combinations(order,2)if u[i]<=u[j]]==[(4,9)]and u[4]<u[9]
 e=enum()
 h=dict(normalized=list(map(str,literal(a))),order=[labels[j]for j in order],dichotomy=d,tightened=d2,
         witness=list(map(str,u)),discrete=e)
 dump(here/'rank-check.json',h)
 print(d['upper'],d2['upper'],e['preserve'],e['safe'],e['nearest'])
if __name__=='__main__':main()
