from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Certify the entire coefficient box and count all the vertices on the optimal face.
Standard library. Integers with conservative outward rounding, or exact fractions.
This file does not load the generating script, its optimizer or NumPy.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product,combinations
if not __debug__:raise RuntimeError("assertions required")
folder=r/'kandala'
def dot(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
def ab(x):return [abs(v)for v in x]
def supply(b,t):return all(x=='I'or x==u for x,u in zip(t,b,strict=True))
def code(x):return 1 if x.bit_count()%2==0 else -1
def transpose(M):return list(zip(*M,strict=True))
def mul(A,B):
 t=transpose(B);return [[dot(a,b)for b in t]for a in A]
def mv(A,x):return [dot(a,x)for a in A]
def walsh(n,c):return code(int(f'{n:04b}'[::-1],2)&c)
def lift():
 # X is 0, Z is 1. First 36 mass variations are compensated in the last 16.
 D=[[16*int(i==j)for j in range(46)] for i in range(36)]
 D.extend([-1]*36+[walsh(i,j)for j in range(1,16)if j.bit_count()<=2]for i in range(16))
 K=[tuple(walsh(i,j)for j in range(16)if j.bit_count()>2)for i in range(16)]
 assert all(sum(t)==0 for t in transpose(D)+transpose(K))
 return D,K
@lru_cache(None)
def det(M):
 if len(M)==1:return M[0][0]
 return sum((-1)**j*q*det(tuple(h[:j]+h[j+1:]for h in M[1:]))for j,q in enumerate(M[0]))
def ceil(q):return -((-q.numerator)//q.denominator)
def floor(q):return q.numerator//q.denominator
def scaled_root(a,sq):
 # floor(a sqrt(sq)) with the correct direction for negative a
 r=a*a*sq;v=math.isqrt(floor(r))
 if a<0:return -v if v*v==r else -v-1
 return v
def prove(root=False):
 data=load(folder/'terms.json')['items']['6']['coefficients_millionths']
 ref=load(folder/'global.json');B=ref['bases'];d=load(folder/('root-box.json'if root else 'box.json'))
 if root:
  assert d['bases']==B
  ref=d
 c=[F(abs(q),10**6)for q in data.values()]
 N=ref['denom'];w=ref['counts'];assert N==sum(w)
 D,K=lift()
 A=[[int(supply(b,t))for b in B]for t in data]
 assert len(set(B))==len(B)==52 and len(A)==164
 assert all(w[B.index(b[3:]+b[:3])]==v for b,v in zip(B,w))
 assert all(abs(data[x[3:]+x[:3]])==abs(v)for x,v in data.items())
 assert B[36:]==sorted(a+'Z'+b+h+'Z'+z for a,b,h,z in product('XZ',repeat=4))
 assert not any(any(x)for x in mul([a[36:]for a in A],K))
 assert len(set(B[:36]))==36 and all(any(sum(a)==1 and a[j]for a in A)for j in range(36))
 L=mul(A,D)
 p=[F(v,N)for v in mv(A,w)]
 S=d['S'];Z=d['scale'];rad=d['box']
 assert Z==10**20 and len(S)==46 and len(rad)==46 and all(len(v)==46 and all(type(u)==int for u in v)for v in S)
 assert all(type(t)==int and t>0 for t in rad)
 # Rational preconditioner S/Z, R=(S/Z)L^t diag(h). h_i is the derivative magnitude up to a factor.
 # Lower integer enclosures R0/Q, G0/Q of R and R diag(1/p), each error < 1/Q.
 Q=10**25
 P=mul(S,transpose(L))
 if root:
  hsq=[u*u/v**3 for u,v in zip(c,p)]
  R0=[[scaled_root(F(u*Q,Z),sq)for sq,u in zip(hsq,row)] for row in P]
  G0=[[scaled_root(F(u*Q,Z)/v,sq)for sq,u,v in zip(hsq,row,p)] for row in P]
 else:
  h2=[(u/v)**2 for u,v in zip(c,p)]
  R0=[[floor(u*Q*h/Z)for h,u in zip(h2,row)] for row in P]
  G0=[[floor(u*Q*h/v/Z)for h,u,v in zip(h2,row,p)] for row in P]
 normL=[sum(ab(col))for col in transpose(L)]
 E=[[abs(int(i==j)*Q-x)+normL[j] for j,x in enumerate(row)] for i,row in enumerate(mul(G0,L))]
 b=[abs(sum(row))+len(c)for row in R0]
 assert max(map(sum,E))*10**7<Q # nonsingular preconditioner and full column rank of L
 # u lies in the box |u| <= rad/Z. Require strictly positive masses.
 margin=[F(t,N)-F(dot(ab(row),rad),Z)for t,row in zip(w,D)]
 assert min(margin)>0
 tmax=[F(dot(ab(row),rad),Z)/q for row,q in zip(L,p)]
 emax=[F(1,2000000)/q for q in c]
 assert max(tmax)<F(16,10000) and max(emax)<F(45,100000)
 if root:
  # Taylor expansion to degree one of (1+e)(1+t)^(-3/2), interval remainder.
  rho=[F(3,2)*e*t+F(15,8)*(1+e)*t*t/(1-t)**4 for e,t in zip(emax,tmax)]
  den=3;factor=2;linear=1
 else:
  rho=[(e+t)*(e+3*t+2*t*t)/(1-t)**2 for e,t in zip(emax,tmax)]
  # Exact expansion (1+e)^2/(1+t)^2 = 1+2(e-t)+(e-t)(e-3t-2t^2)/(1+t)^2.
  den=2;factor=1;linear=2
 rem=[ceil(Z*x)for x in rho]
 mult=[ceil(linear*Z*x)+u for x,u in zip(emax,rem)]
 def reach(g):
  return [den*dot(u,rad)+factor*(v*Z+dot([abs(k)+1 for k in row],g)) for u,v,row in zip(E,b,R0)]
 er=reach(rem);dst=reach(mult)
 ratio=max(F(x,den*Q*z)for x,z in zip(dst,rad))
 assert ratio<F(93,100)
 # A stationary point in the box is globally optimal. Strictly exclude every other basis.
 if root:
  lower=sum(scaled_root(Q*ci*(1-e),1/(pi*(1+t)))for ci,pi,e,t in zip(c,p,emax,tmax))
  slopes=[-scaled_root(-Q*ci*(1+e),1/(pi*(1-t))**3)for ci,pi,e,t in zip(c,p,emax,tmax)]
 else:
  lower=sum(floor(Q*ci*ci/pi*(1-e)**2/(1+t))for ci,pi,e,t in zip(c,p,emax,tmax))
  slopes=[ceil(Q*h*((1+e)/(1-t))**2)for h,e,t in zip(h2,emax,tmax)]
 off=[sum(x for q,x in zip(data,slopes)if supply(a,q))for a in map(''.join,product('XYZ',repeat=6))if a not in B]
 assert len(off)==677 and (lower-max(off))*1000>Q
 # When using fixed printed-table weights, the linear term around the optimum is zero
 # since both designs have support in the common face. Sum the individual Taylor remainders.
 if root:
  excess=sum(-scaled_root(-Q*F(3,8)*ci*(1+e)*t*t,1/(pi*(1-t)**5))for ci,pi,e,t in zip(c,p,emax,tmax))
 else:
  excess=sum(ceil(Q*ci**2*(1+e)**2*t*t/(pi*(1-t)**2))for ci,pi,e,t in zip(c,p,emax,tmax))
 assert excess*10**6 < lower
 # Zeros that may move are controlled by one or two linear forms.
 l1=[0]*16;l2=[0]*16
 for j,z in zip([1,4,11,14],[1,-1,-1,1]):l1[j]=z
 for j,z in zip([1,4,6,7,9,13],[1,-1,-1,-1,1,1]):l2[j]=z
 l3=[0]*16
 for j,z in zip([2,7,8,13],[1,-1,-1,1]):l3[j]=z
 lines=[l3] if root else [l1,l2]
 assert not any(any(x)for x in mul(lines,K))
 assert mv(lines,w[-16:])==[0]*len(lines)
 C=mul(lines,D[-16:])
 if root:assert any(C[0])
 else:assert any(x*v-y*u for (x,y),(u,v) in combinations(transpose(C),2))
 # Perturb a single coefficient by +0.45 millionths. Show both forms strictly positive.
 term='IIIXZZ';j=list(data).index(term);assert data[term]==6154
 eps=F(45,10**8)/c[j]
 signed=[]
 for row in C:
  mid=dot(row,[v[j]for v in R0])*eps*factor*linear/(den*Q)
  uncertainty=F(dot(ab(row),er),den*Q*Z)+F(factor*linear,den)*sum(ab(row))*eps/Q
  assert mid-uncertainty>F(2,10**7)
  signed.append([floor((mid-uncertainty)*10**12),ceil((mid+uncertainty)*10**12)])
 result=dict(frozen_rel_max_1e12=ceil(F(excess*10**12,lower)),box_ratio_ceil_per_million=ceil(ratio*10**6),lower_floor_1e9=lower//(Q//10**9),
             other_derivatives_ceil_1e9=ceil(F(max(off)*10**9,Q)),positive_min_floor_1e12=floor(min(margin)*10**12),
             coefficient='IIIXZZ',changed='0.00615445',two_contrasts_1e12=signed)
 result.update(vertices(D[-16:],K,w[-16:],N,rad,Z,lines,root))
 return result

def vertices(D,K,w,N,rad,Z,lines,root):
 count=Counter();groups=defaultdict(list);stable=[]
 for S in combinations(range(16),5):
  mat=tuple(K[i]for i in S);p=det(mat)
  if not p:count['dependent']+=1;continue
  near=[];ok=True
  for j in range(16):
   if j in S:continue
   v=[0]*16;v[j]=abs(p)
   for h,i in enumerate(S):
    v[i]=-det(mat[:h]+(K[j],)+mat[h+1:])*(1 if p>0 else -1)
   centre=dot(v,w)*Z
   error=dot(ab(mul([v],D)[0]),rad)*N
   if centre < -error:ok=False;break
   if centre<=error:near.append((v,j))
  if not ok:count['negative']+=1;continue
  if not near:count['always11']+=1;stable.append(S);continue
  (v,j),=near
  # v[j]=|det|, hence the one possibly vanishing mass is exactly the signed contrast.
  k,=[i for i,row in enumerate(lines)if all(vv==v[j]*u*row[j]for u,vv in zip(row,v))]
  zeros=tuple(sorted((*S,j)));groups[k,zeros].append((j,lines[k][j]))
  count['special']+=1
 if root:
  assert count==Counter(dependent=1360,negative=2940,always11=52,special=16)
  assert Counter(k for k,z in groups)=={0:4}
 else:
  assert count==Counter(dependent=1360,negative=2955,always11=27,special=26)
  assert Counter(k for k,z in groups)=={0:5,1:1}
 records=[]
 for (k,z),terms in sorted(groups.items()):
  assert sorted(terms)==[(j,h)for j,h in enumerate(lines[k])if h]
  assert {h:sum(1 for _,t in terms if t==h)for h in (-1,1)}=={-1:k+2,1:k+2}
  records.append(dict(contrast=k+1,zeros=z))
 scenarios=[]
 if root:return dict(bases=count,special=records,stable=stable,scenarios=[dict(zero=True,vertices46=4,vertices47=52),dict(zero=False,vertices46=0,vertices47=60)])
 for z1,z2 in product([True,False],repeat=2):
  n46=5*z1+z2;n47=27+10*(1-z1)+3*(1-z2)
  scenarios.append(dict(first_zero=z1,second_zero=z2,vertices46=n46,vertices47=n47))
 return dict(bases=count,special=records,stable=stable,scenarios=scenarios)
if __name__=='__main__':
 a,b=prove(),prove(True)
 # Smallest common menu is the smallest union of a vertex support from each model.
 def zeros(z):return z['stable']+[s['zeros']for s in z['special']]
 candidates={tuple(sorted(set(i)&set(j))) for i,j in product(zeros(a),zeros(b))}
 shared=sorted(set(a['stable'])&set(b['stable']))
 assert sorted(v for v in candidates if len(v)>=5)==shared and len(shared)==23
 result=dict(variance=a,rms=b,common_zeros=shared,common_min=47)
 for record in [a,b]:print({k:v for k,v in record.items()if k not in ('stable','special')})
 print('common',len(shared),shared[0]);dump(folder/'box-check.json',result)
