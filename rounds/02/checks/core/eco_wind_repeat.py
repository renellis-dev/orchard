from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Differently implemented check of the wind example. Decimal, 64 digits.
Here the rounded intermediate table is never loaded into a formula.
We use stars-and-bars and integer products, then forward calculation.
"""
from decimal import Decimal as D,getcontext
from math import prod
from functools import lru_cache
getcontext().prec=64
f=r/'environment'
raw=load(f/'print.json')['P15']
targets=[[D(v)for v in row]for row in raw['down']]
L=[tuple(D(x)for x in row)for row in raw['levels']]
v0=tuple(map(tuple,raw['counts']))
@lru_cache(None)
def part(c,rev):
 axes=list(zip(*L))
 u,v,p=axes
 if rev:u,v=v,u
 a=prod(t**k for t,k in zip(u,c)if k)
 b=prod((1-t**2)**k for t,k in zip(v,c)if k)
 h=prod((1-t*t-z*z)**k for t,z,k in zip(v,p,c)if k)
 u=a**(D(1)/15);v2=b**(D(1)/15);g=h**(D(1)/15)
 return (1-u**2,(1-v2).sqrt(),1-u**2-v2+g)
def table(counts):
 T=[[(D('.75'),D('.4'),D('.59'))for j in range(6)]for i in range(6)]
 for k,(i,j)in enumerate(itertools.combinations(range(6),2)):
  T[i][j]=part(counts[k],False)
  T[j][i]=part(counts[k],True)
 return tuple(map(tuple,T))
@lru_cache(None)
def subtotal(row):
 a,b,c=[prod(col)**(D(1)/6) for col in zip(*row)]
 u,v,w=(1-a).sqrt(),b,(a-c).sqrt()
 return u,v,w,10*abs((3*u-w/2)**2-(v/2-w)**2).sqrt()
def calc(T):
 x=[subtotal(row)for row in T]
 k=sum(a[-1]for a in x)
 return [row+(row[-1]/k,) for row in x]
def valid(T):return all(abs(u-t)<D('0.0005') for vals,row in zip(calc(T),targets)for u,t in zip(vals,row))
def swapped(t,i,cp):
 v=t[1]
 return (t[0],v[:i]+(cp,)+v[i+1:])+t[2:]
def broad(T):
 # Build an independent, slightly enlarged range from each rounded row coordinate.
 u,v,w=targets[1][:3]
 eps=D('.000500001')
 out=[]
 for j in (0,2,3,4,5):
  row=T[1][:j]+T[1][j+1:]
  ra,rb,rc=map(prod,zip(*row))
  (amin,amax)=[(1-m*m)**6/ra for m in (u+eps,u-eps)]
  (bmin,bmax)=[m**6/rb for m in (v-eps,v+eps)]
  (cmin,cmax)=[(1-m*m-n*n)**6/rc for m,n in ((u+eps,w+eps),(u-eps,w-eps))]
  aa=((1-amax).sqrt(),(1-amin).sqrt())
  ab=(1-bmax*bmax,1-bmin*bmin)
  ac=(ab[0]-(amax-cmin),ab[1]-(amin-cmax))
  ranges=[(int((lo*n)**15)-1,int((hi*n)**15)+2)for (lo,hi),n in zip((aa,ab,ac),(10,100,100))]
  out.append((j,*ranges))
 return out
def search(T):
 bins=broad(T)
 # Also show that the broad filter is a superset of the certified necessary ranges.
 cert=load(f/'wind-inverse.json')
 for j,*limits in bins:
  for (x,y),(u,v) in zip(limits,cert['target'][str(j+1)]['candidate_range']):assert x<=u and y>=v
 hits=[];count=0
 for rev in (False,True):
  powers=[]
  for u,v,t in L:
   if rev:u,v=v,u
   m=(int(u*10),int((1-v*v)*100),int((1-v*v-t*t)*100))
   powers.append([(a**k,b**k,c**k)for a,b,c in [m]for k in range(16)])
  for cuts in itertools.combinations(range(23),8):
   c=tuple(b-a-1 for a,b in zip((-1,)+cuts,cuts+(23,)))
   q=r0=s=1
   for j,k in enumerate(c):
    if k:
     x,y,z=powers[j][k];q*=x;r0*=y;s*=z
   count+=1
   for j,(a,b),(d,e),(g,h) in bins:
    if a<=q<=b and d<=r0<=e and g<=s<=h and valid(swapped(T,j,part(c,rev))):hits.append((j,rev,c))
 assert count==980628 and hits==[(3,False,v0[5])]
 return hits
def orders():
 data=load(f/'wind-all.json');count=0;distances=Counter()
 rowkeys=list(itertools.combinations(range(6),2))
 def rank(T):
  return ''.join(str(x+1)for x in sorted(range(6),key=lambda j:-subtotal(T[j])[3]))
 for k,c in enumerate(v0):
  for a,h in enumerate(c):
   if not h:continue
   for b in range(9):
    if a==b:continue
    cc=list(c);cc[a]-=1;cc[b]+=1
    M=table(v0[:k]+(tuple(cc),)+v0[k+1:])
    p=rank(M);q=rank(swapped(M,3,M[1][2]))
    v=data[count]
    assert v['pair']=='C%d,C%d'%tuple(i+1 for i in rowkeys[k])and (a+1,b+1,p,q)==(v['before'],v['after'],v['direct'],v['duplicate'])
    if p!=q:distances[abs(a-b)]+=1
    count+=1
 assert count==496 and sum(distances.values())==24
 return dict(distinct=count,distance_changes=distances)
if __name__=='__main__':
 T=table(v0);assert not valid(T)
 hits=search(T)
 result=dict(matches=hits,verification=orders())
 dump(f/'wind-repeat.json',result);print(result)
