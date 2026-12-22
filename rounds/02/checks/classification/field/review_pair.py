"""Second implementation. Differentiate counts directly and bound tail overlaps."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import *
from fractions import Fraction as F
from itertools import combinations,product
if not __debug__:raise RuntimeError('Use Python without -O')
keys=['NS10','NS20','MS','MC']
# Transposed and augmented, fifth prediction value = pooled other.
orig=[
 [[317,23,0,0],[61,120,0,0],[2,4,60,0],[35,29,0,8],[0]*4],
 [[377,79,0,0],[2,72,0,0],[33,5,60,0],[3,20,0,8],[0]*4],
 [[305,64,0,0],[90,94,0,0],[18,13,60,0],[0,0,0,2],[2,5,0,6]],
 [[379,50,0,5],[19,101,0,0],[7,7,60,0],[1,0,0,3],[9,0,0,0]]]
def prepare(X):
 R=[sum(r)for r in X]
 C=[sum(t)for t in zip(*X)]+[0];N=sum(R)
 A=sum(X[i][i]for i in range(4))
 E=N-A
 B=N*N-sum(a*b for a,b in zip(R,C))
 D=[[N*E*(2*N-C[i]-R[j])-(E+N*(i!=j))*B for j in range(4)]for i in range(5)]
 # After transposition, C[i] for extra category has zero support.
 return B,E,D
def prep(X):
 B,E,D=prepare(X)
 agg=0;V=0;lines=[]
 for j in range(4):
  levels=sorted((D[i][j],X[i][j])for i in range(5)if X[i][j])
  base=levels[0][0];tot=sum(t for d,t in levels);s1=sum(t*d for d,t in levels)
  agg+=s1;V+=sum(t*d*d for d,t in levels)
  jumps=[];h=tot;before=base
  for score,sz in levels:
   if score!=before:jumps.append((score-before,h))
   h-=sz;before=score
  lines.append((base,s1,jumps,tot))
 assert agg==0
 return B,E,V,lines
def sub(i,m):
 if i==3:assert m==18;return [prep(orig[i])]
 X=orig[i];A=[a[1]for a in X]
 # Include only nonzero bins with count removable; last removal determined by sum.
 ns=[j for j,x in enumerate(A)if x]
 out=[]
 for v in product(*(range(min(A[j],m)+1)for j in ns[1:])):
  z=m-sum(v)
  if not 0<=z<=A[ns[0]]:continue
  Y=[b[:]for b in X]
  for j,u in zip(ns,(z,)+v):Y[j][1]-=u
  out.append(prep(Y))
 return out
def checkkey(ab,n,L,U,answer):
 lo=hi=None;sign=[0]*3;ext=[0]*2;below=above=0;negcross=0
 for b,e,v,t in L:
  for c,f,w,s in U:
   same=diff=0
   for (mi,u,a,k),(mj,y,d,l) in zip(t,s):
    assert k==l
    q=mi*y+mj*u-k*mi*mj
    same+=q;diff+=q
    for dx,x in a:
     for dy,h in d:
      same+=dx*dy*(x if x<h else h)
      if x+h>k:diff+=dx*dy*(x+h-k)
   gap=b*f-c*e
   sign[0 if gap<0 else 2 if gap>0 else 1]+=1
   num=(n*gap*b*c)**2
   S=c**4*v+b**4*w;factor=2*(b*c)**2
   lower=S-factor*same;upper=S-factor*diff
   assert upper>=lower>0
   if lo is None or num*lo[1]<lo[0]*upper:lo=(num,upper)
   if hi is None or num*hi[1]>hi[0]*lower:hi=(num,lower)
   if gap<0 and num*ext[1]>ext[0]*lower or gap<0 and ext[1]==0:ext=(num,lower)
   below+=num*625<=2401*upper
   above+=num*625<=2401*lower
   if gap<0 and num*625>2401*lower:negcross+=1
 assert sign==answer['sign'] and below==answer['below'][0] and above==answer['below'][1]
 assert F(*lo)==F(answer['low'][0]['z2'])and F(*hi)==F(answer['high'][1]['z2'])
 return dict(key=ab,n=sum(sign),below=below,above=above,reverse_cross=negcross,max_reverse=(math.sqrt(F(*ext))if ext[1]else None))
def verify_witness(e,j):
 X,Y=e['left'],e['right']
 if j==2:assert e['joint']is None;return
 rows=[]
 for mat in (X,Y):
  t=list(zip(*mat[:4]));B,E,D=prepare(t);N=sum(map(sum,t))
  rows.append((F(B-N*E,B),[[F(d,B**2)for d in row]for row in D]))
 A,M=rows[0];B,T=rows[1]
 LX=[[0]*5 for _ in range(5)];LY=[[0]*5 for _ in range(5)]
 v=0;b=[F(0)for _ in range(4)]
 for i,a,c,t in e['joint']:
  assert int(t)==t>0
  LX[i][a]+=t;LY[i][c]+=t
  z=M[a][i]-T[c][i];v+=z*z*t;b[i]+=z*t
 assert LX==X and LY==Y and sum(b)==0
 if j>=3:v-=sum(u*u/sum(row) for u,row in zip(b,X))
 assert F(e['z2'])==(A-B)**2/v
def main():
 seen=load(r/'field/history.json');series=load(r/'field/pairing.json')
 batches=[];ne=0
 for i,k in enumerate(keys):
  assert [list(a)for a in zip(*orig[i])]+[[0]*5]==seen['observed'][i]['matrix']
 for v in list(seen['common641'].values())+list(series.values()):
  for e in v['low'],v['high']:
   for j,wit in enumerate(e):verify_witness(wit,j);ne+=int(j!=2)
 for d in range(19):
  k=4 if d==18 else 3
  q=[sub(i,d)for i in range(k)]
  for i,j in combinations(range(k),2):
   name=keys[i]+'-'+keys[j];ab=str(d)+'/'+name
   y=series[ab] if j!=3 else seen['common641'][name]
   if d==18:assert y==seen['common641'][name]
   batches.append(checkkey(ab,659-d,q[i],q[j],y))
  print(d,batches[-(6 if d==18 else 3)],flush=True)
 dump(r/'field/pair_review.json',dict(witnesses=ne,n=sum(b['n']for b in batches),checks=batches))
if __name__=='__main__':main()
