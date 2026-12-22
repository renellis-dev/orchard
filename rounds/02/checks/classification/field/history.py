from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import *
from fractions import Fraction as F
from math import sqrt
from itertools import combinations
names=('NS10','NS20','MS','MC')
labels=('conifer','deciduous','agriculture','water','bare','shadow','cloud')
# Rows = reference, columns = predictions. Tables A.6-A.9, NASA NTRS 19760007479 pp.27-28.
raw=[[[317,61,2,35],[23,120,4,29],[0,0,60,0],[0,0,0,8]],
     [[377,2,33,3],[79,72,5,20],[0,0,60,0],[0,0,0,8]],
     [[305,90,18,0,2,0,0],[64,94,13,0,0,5,0],[0,0,60,0,0,0,0],[0,0,0,2,0,6,0]],
     [[379,19,7,1,9],[50,101,7,0,0],[0,0,60,0,0],[5,0,0,3,0]]]
old=[(.60271,.60479,.60686),(.58348,.58573,.58799),(.47326,.47581,.47837),(.71631,.71846,.72001)]
updated=[.00073735,.00087456,.00109972,.00076218]
zstat=[.47475,3.00930,-2.93550,2.47390,-3.28090,-5.62360]
def square(X,n):
 return [(row+[0]*n)[:n] for row in (X+[[0]]*n)[:n]]
def score(x):
 d=len(x);I=range(d);rows=list(map(sum,x));cols=list(map(sum,zip(*x)))
 n=sum(rows);D=sum(x[i][i]for i in I);p=F(D,n)
 s=F(sum(a*b for a,b in zip(rows,cols)),n*n)
 k=(p-s)/(1-s)
 t=F(sum(x[i][i]*(rows[i]+cols[i])for i in I),n*n)
 # Legacy and corrected fourth components.
 def fourth(R,C):return F(sum(x[i][j]*(R[i]+C[j])**2 for i in I for j in I),n**3)
 def variance(u):return (p*(1-p)/(1-s)**2+2*(1-p)*(2*p*s-t)/(1-s)**3+(1-p)**2*(u-4*s*s)/(1-s)**4)/n
 u0,u=fourth(rows,cols),fourth(cols,rows)
 v0,v=variance(u0),variance(u)
 # Independent delta-method implementation below
 g=[[(int(i==j)-(1-k)*F(cols[i]+rows[j],n))/(1-s)for j in I]for i in I]
 mu=sum(x[i][j]*g[i][j]for i in I for j in I)/n
 a=[[v1-mu for v1 in row]for row in g]
 vd=sum(x[i][j]*a[i][j]**2 for i in I for j in I)/n**2
 assert vd==v
 return dict(n=n,D=D,R=rows,C=cols,p=p,s=s,k=k,t=t,u0=u0,u=u,v0=v0,v=v,a=a,matrix=x)
def ci(K,V,n=1):
 return [float(K)+j*1.96*sqrt(V/n) for j in (-1,0,1)]
def vec(X):
 # Scores in integer arithmetic. U[i,j]/q^2 equals the centered influence per observation, divided by n.
 R=list(map(sum,X));C=list(map(sum,zip(*X)));I=range(len(X))
 n=sum(R);E=n-sum(X[i][i]for i in I);q=n*n-sum(a*b for a,b in zip(R,C))
 H=[[q*(i==j)-E*(C[i]+R[j]) for j in I]for i in I]
 mu=sum(sum(a*b for a,b in zip(h,x))for h,x in zip(H,X))
 U=[[n*z-mu for z in row]for row in H]
 vs=sum(sum(y*y*b for y,b in zip(u,x))for u,x in zip(U,X))
 return dict(X=X,q=q,k=F(q-n*E,q),U=U,v=F(vs,q**4),R=R,sort=[sorted((t,j,x)for j,(t,x)in enumerate(zip(u,row))if x)for u,row in zip(U,X)])
def cross(one,two,align,cert=False):
 # Repeated adjacent interchange maximizes the scalar product for co-sorted rows.
 val=0;A=[]
 assert one['R']==two['R']
 for i,(ra,rb) in enumerate(zip(one['sort'],two['sort'])):
  a=[[x,j,t]for t,j,x in ra]
  b=[[x,j,t]for t,j,x in (rb if align else rb[::-1])]
  while a:
   u,k,v=a[-1];z,l,t=b[-1];cut=min(u,z)
   val+=v*t*cut
   if cert:A.append((i,k,l,cut))
   a[-1][0]-=cut;b[-1][0]-=cut
   if u==cut:a.pop()
   if z==cut:b.pop()
  assert not b
 return F(val,(one['q']*two['q'])**2),A
def dm(one,two,cert=False):
 diff=one['k']-two['k'];var=one['v']+two['v']
 cov=[cross(one,two,j,cert)for j in [False,True]]
 assert cov[0][0]<=cov[1][0] and var>2*cov[1][0]
 v=[var-2*c[0]for c in cov]
 Z=[diff**2/z for z in v]
 def conditional():
  # Subtract between-reference variance from the paired variance; exact weights fixed.
  def part(y):
   return [F(sum(t*x for t,j,x in row),y['q']**2) for row in y['sort']]
  h=sum((a-b)**2/R for a,b,R in zip(part(one),part(two),one['R'])if R)
  assert 0<=h<v[1]
  return [diff**2/(z-h)for z in v]
 return dict(low=Z[0],high=Z[1],ind=diff**2/var,cond=conditional(),witness=[a for c,a in cov])
def fold(X):
 # Keep out-of-domain predictions as errors. Reference rows have no "other".
 return [r[:4]+[sum(r[4:])]for r in X]+[[0]*5]
def alloc(n,k):
 if k==1:yield[n];return
 for a in range(n+1):
  for z in alloc(n-a,k-1):yield[a]+z
def complete(p):
 X=fold(raw[3]);X[1]=[a+b for a,b in zip(X[1],p)]
 return X
def bounds():
 L=[vec(fold(t))for t in raw[:3]]
 out={};count=0
 for a in alloc(18,5):
  last=vec(complete(a));count+=1
  for i,j in combinations(range(4),2):
   if j!=3 and count>1:continue
   x=L[i];y=last if j==3 else L[j]
   rec=dm(x,y)
   z2=(rec['low'],rec['high'],rec['ind'],*rec['cond'])
   key=names[i]+'-'+names[j]
   if key not in out:
    out[key]=dict(lo=list(z2),hi=list(z2),min_fill=[a]*5,max_fill=[a]*5,below=[0]*5,total=0)
   cur=out[key]
   for t,e in enumerate(z2):
    if e<cur['lo'][t]:cur['lo'][t]=e;cur['min_fill'][t]=a
    if e>cur['hi'][t]:cur['hi'][t]=e;cur['max_fill'][t]=a
    cur['below'][t]+=e*625<=2401 # z <= 1.96
   cur['total']+=1
   if j==3 and i==0:
    if count==1 or y['k']<klo:klo=y['k'];ap=a
    if count==1 or y['k']>khi:khi=y['k'];bp=a
 assert count==7315
 for z in out.values():
  z['z_at_lo']=[sqrt(x)for x in z['lo']];z['z_at_hi']=[sqrt(x)for x in z['hi']]
 return out,dict(low=klo,high=khi,L=ap,H=bp,n=count)
def thin(row,b):
 if len(row)==1:
  if row[0]>=b:yield[row[0]-b]
  return
 for t in range(min(row[0],b)+1):
  for q in thin(row[1:],b-t):
   yield[row[0]-t]+q
def crop(X,R):
 return itertools.product(*(list(thin(row,sum(row)-n))for row,n in zip(X,R)))
def fast(X):
 v0=vec(X);q=v0['q'];n=sum(v0['R'])
 E=n-sum(row[i]for i,row in enumerate(X))
 us=[[y for y,j,x in row for _ in range(x)]for row in v0['sort']]
 # cumulative sums in first argument, constant runs from the second
 sums=[list(itertools.accumulate(row,initial=0))for row in us]
 spans=[]
 for row in v0['sort']:
  end=0;block=[]
  for y,j,x in row:
   block.append((end,end+x,y));end+=x
  spans.append(block)
 s2=sum(y*y for row in us for y in row)
 return X,q,q*q,E,s2,sums,spans
def exactscans(left,right,n):
 # enumerate the complete aligned observation tables up to within-reference couplings.
 R=[sum(row)for row in left[0][0]];prod=math.lcm(*[x for x in R if x])
 weights=[(i,prod//x)for i,x in enumerate(R)if x]
 thresholds=[0]*5
 mi=[(10**30,1)]*5;ma=[(-1,1)]*5;whichlo=[None]*5;whichhi=[None]*5
 sign=[0,0,0]
 for u,(X,p,P,e,sx,rows,_)in enumerate(left):
  for v,(Y,q,Q,f,sy,_,runs)in enumerate(right):
   sign[1+int(f*p>e*q)-int(f*p<e*q)]+=1
   a=b=adj=0
   for i,h in weights:
    buf=rows[i]
    adj+=(buf[-1]*Q-right[v][5][i][-1]*P)**2*h
    for l,k,y in runs[i]:
     a+=y*(buf[k]-buf[l]);b+=y*(buf[-l-1]-buf[-k-1])
   S=sx*Q*Q+sy*P*P
   delta=(n*(f*p-e*q)*p*q)**2
   low=S-2*b*P*Q;high=S-2*a*P*Q
   assert low>=high and high*prod>adj
   for j,(num,den)in enumerate([(delta,low),(delta,high),(delta,S),(delta*prod,low*prod-adj),(delta*prod,high*prod-adj)]):
    if num*625<=2401*den: thresholds[j]+=1
    if num*mi[j][1]<mi[j][0]*den:mi[j]=(num,den);whichlo[j]=(u,v)
    if num*ma[j][1]>ma[j][0]*den:ma[j]=(num,den);whichhi[j]=(u,v)
 def witness(ind,j,ans):
  u,v=ind;A=vec(left[u][0]);B=vec(right[v][0]);res=dm(A,B,True)
  z2=[res['low'],res['high'],res['ind'],*res['cond']][j]
  assert z2==F(*ans)
  return dict(left=A['X'],right=B['X'],joint=res['witness'][j%3]if j!=2 else None,abs_z=sqrt(z2),z2=z2)
 return dict(sign=sign,total=sum(sign),below=thresholds,
             z_at_lo=[sqrt(F(*e))for e in mi],z_at_hi=[sqrt(F(*e))for e in ma],
             low=[witness(k,j,mi[j])for j,k in enumerate(whichlo)],high=[witness(k,j,ma[j])for j,k in enumerate(whichhi)])
def common641():
 R=[415,158,60,8,0]
 sets=[[fast(list(t))for t in crop(fold(x),R)]for x in raw]
 assert [len(t)for t in sets]==[770,875,840,1]
 ans={}
 for i,j in combinations(range(4),2):
  key=names[i]+'-'+names[j]
  z=exactscans(sets[i],sets[j],641)
  print('641',key,z['total'],z['sign'],*[list(map(lambda t:round(t,6),z[k]))for k in ('z_at_lo','z_at_hi')],z['below'],flush=True)
  ans[key]=z
 return ans
def critical():
 out=[]
 for t in range(19):
  R=[415,176-t,60,8,0];rec={}
  for name,x in zip(names,raw):
   arr=sorted((vec(list(a))['k'],a)for a in crop(fold(x),R))
   if arr:rec[name]=dict(lo=arr[0][0],hi=arr[-1][0],argmin=arr[0][1],argmax=arr[-1][1],n=len(arr))
  out.append(rec)
 assert next(i for i,z in enumerate(out)if z['NS10']['lo']<z['NS20']['hi'])==7
 return out
def serial(d):
 if isinstance(d,F):return str(d)
 if isinstance(d,(list,tuple)):return [serial(e)for e in d]
 if isinstance(d,dict):return {k:serial(v) for k,v in d.items()}
 return d
def trace():
 s=[score(square(t,4))for t in raw]
 z=[score(fold(t))for t in raw]
 assert [t['n']for t in s]==[659,659,646,632]
 for i,(t,y) in enumerate(zip(s,z)):
  for a in [t,y]:
   e=vec(a['matrix']);assert a['v']==e['v'] and a['k']==e['k']
   for j,row in enumerate(a['matrix']):
    for w2,_ in enumerate(row):
     assert a['a'][j][w2]/a['n']==F(e['U'][j][w2],e['q']**2)
  assert abs(float(t['k'])-old[i][1])<.000005 and abs(float(t['v0'])-updated[i])<1e-8
  t['1981']=old[i];t['1982_var']=updated[i]
  t['rebuild']=ci(t['k'],t['v0'],t['n'])
  t['delta81']=[a-b for a,b in zip(t['rebuild'],old[i])]
  t['after_scale']=ci(t['k'],t['v0']);t['after_both']=ci(t['k'],t['v'])
 tab=[]
 for t,(i,j)in enumerate(combinations(range(4),2)):
  A,B=s[i],s[j]
  d=float(A['k']-B['k'])
  f=lambda key:d/sqrt(A[key]+B[key])
  zp=f('v0');zc=f('v')
  assert abs(zp-zstat[t])<.00021
  tab.append(dict(pair=names[i]+'-'+names[j],published=zstat[t],v1982=zp,corrected=zc,
   legacy_se_z=d/sqrt(A['v0']/A['n']+B['v0']/B['n'])))
 return dict(raw=raw,names=names,labels=labels,legacy=s,observed=z,comparison=tab)
def main():
 out=trace()
 out['fill'],out['mc']=bounds()
 out['critical']=critical()
 out['common641']=common641()
 dump(r/'field/history.json',serial(out))
 print('history',sha(r/'field/history.json'))
if __name__=='__main__':main()
