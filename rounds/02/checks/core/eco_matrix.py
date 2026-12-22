from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Report literal and rounding-aware checks. Human interpretation is separate."""
from eco_box import *
pdir=r/'environment'
X=load(pdir/'print.json')
def printed(s,units=1):
 return bounds((F(s)-wid(s))/units,(F(s)+wid(s))/units)
def rectified(d):
 N=d['n']
 raw=d['A']
 M=[[z('1')if i==j else printed(s)if '.' in s else z(s)for j,s in enumerate(row)]for i,row in enumerate(raw)]
 pairs=[]
 for i in range(N):
  for j in range(i+1,N):
   x,y=M[i][j],M[j][i]
   if x.lo*y.lo>B*B or x.hi*y.hi<B*B:
    pairs.append([i+1,j+1]);continue
   X,Y=1/y,1/x
   M[i][j]=box(max(x.lo,X.lo),min(x.hi,X.hi))
   M[j][i]=box(max(y.lo,Y.lo),min(y.hi,Y.hi))
 return pairs,M
def intersect(sets):
 lo=max(x.lo for x in sets);hi=min(x.hi for x in sets)
 return box(lo,hi)
def probabilities(v):
 # tight for independent rectangular boxes
 L=sum(q.lo for q in v);H=sum(q.hi for q in v)
 return [box(t.lo*B//(H-t.hi+t.lo),ceil(t.hi*B,L-t.lo+t.hi))for t in v]
def project(v):
 L=sum(x.lo for x in v);H=sum(x.hi for x in v)
 return [box(max(x.lo,B-H+x.hi),min(x.hi,B-L+x.lo))for x in v]
def multiply(A,T):
 return [[dot(v,row)for row in trans(T)]for v in A]
def perron(A):
 # If x>0, each component of Perron vector normalized to sum=1 is between
 # extreme normalized columns of A^t. Positive test vectors also bound rho.
 n=len(A);T=A;bounds_by_power=[]
 for exp in range(1,17):
  if exp>1:T=multiply(A,T)
  candidates=[probabilities(col)for col in trans(T)]
  bounds_by_power.append([box(min(v.lo for v in col),max(v.hi for v in col))for col in trans(candidates)])
 comp=project([intersect(col)for col in trans(bounds_by_power)])
 p=[1.]*n
 for k in range(32):
  q=[sum(x.mid()*h for x,h in zip(row,p))for row in A];p=[x/sum(q)for x in q]
 p=[z(max(1,round(x*10**14)))for x in p]
 ratios=[dot(row,p)/u for row,u in zip(A,p)]
 return comp,box(min(x.lo for x in ratios),max(x.hi for x in ratios))
def classify(v,t,sc=1):
 # interval disjointness proves impossibility, containment proves rounding.
 bad=[];open0=[]
 assert len(v)==len(t)
 for i,(q,s) in enumerate(zip(v,t)):
  l,h=F(s)-wid(s),F(s)+wid(s)
  if q.lo*sc>h*B or q.hi*sc<l*B:bad.append(i+1)
  elif q.lo*sc<l*B or q.hi*sc>h*B:open0.append(i+1)
 return dict(excluded=bad,unknown=open0,inside=len(t)-len(bad)-len(open0))
def average(A):
 N=trans([probabilities(row)for row in trans(A)])
 return project([sum(row)/len(row)for row in N]),N
def report(d,A):
 n=len(A)
 c,N=average(A);g=project(probabilities([gm(v)for v in A]));e,rho=perron(A)
 out=dict(rho=rho.cert(),estimate=[rho.lo/B,rho.hi/B],EV=certified(e),GM=certified(g),COL=certified(c))
 if 'normal'in d:
  out['normal']=classify(list(itertools.chain(*N)),list(itertools.chain(*d['normal'])))
 if 'weights'in d:
  t=d['weights'];scale=d.get('units',1)
  out['compare']={k:classify(v,t,scale)for k,v in zip(('EV','GM','COL'),(e,g,c))}
  out['sum_possible']=sum(printed(s,scale)for s in t).lo<=B<=sum(printed(s,scale)for s in t).hi
  # Short independent contradiction: entries of Aw/w must equal a single lambda.
  P=[printed(s,scale)for s in t]
  hh=[dot(row,P)/w0 for row,w0 in zip(A,P)]
  lo=max(t0.lo for t0 in hh);hi=min(t0.hi for t0 in hh)
  out['common_lambda']=[lo,hi]
 return out
def quick(x):return ''.join('x'if f['excluded']else '?'if f['unknown']else '+'for f in x.get('compare',{}).values()) + (' '+str(x['normal']['inside'])+'/'+str(len(x['normal']['excluded']))if 'normal'in x else '')
def compute():
 checked={}
 for k,d in X.items():
  v=[[z(t)for t in row]for row in d['A']]
  bad,w0=rectified(d)
  lit=report(d,v);latent=None if bad else report(d,w0)
  print(k,quick(lit),bad[:3],len(bad),quick(latent)if latent else '-',lit.get('sum_possible','-'))
  checked[k]=dict(bad=bad,literal=lit,latent=latent)
 return dict(unit=B,stats=checked)
if __name__=='__main__':dump(pdir/'check-matrix.json',compute())
