from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Check the optimum number of active settings. Integers and fractions only. No import of optimization code."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations,product
folder=r/'kandala'
def predicts(s,P):return all(x=='I'or x==a for a,x in zip(s,P,strict=True))
def goals():
 d=load(folder/'global.json');data=load(folder/'terms.json')['items']['6']['coefficients_millionths']
 assert len(data)==164 and all(abs(t)==abs(data[x[3:]+x[:3]])>1000 for x,t in data.items())
 allb=[''.join(s)for s in product('XYZ',repeat=6)]
 T=['XXX','XXZ','YXY','ZXX','ZXZ','YYY']
 fixed=sorted(a+b for a,b in product(T,repeat=2))
 bins=sorted(a+'Z'+b+c+'Z'+e for a,b,c,e in product('XZ',repeat=4))
 B=d['bases'];assert B==fixed+bins
 N=d['denom'];w=d['counts'];dual=d['dual'];scale=d['scale']
 assert type(N)==type(scale)==int and min(N,scale)>0 and len(w)==52 and sum(w)==N and len(dual)==164
 assert all(type(t)==int and t>0 for t in w+dual)
 assert all(w[i]==w[B.index(b[3:]+b[:3])]for i,b in enumerate(B))
 C=[abs(v)for v in data.values()]
 indices={b:[i for i,x in enumerate(data)if predicts(b,x)]for b in allb}
 p=[sum(t for b,t in zip(B,w)if i in indices[b])for i in range(len(C))]
 assert min(p)>0 and min(dual)*1000>=scale
 H={b:sum(dual[i]**2 for i in ids)for b,ids in indices.items()}
 upper=sum(Q(c*c*N,x*10**12)for x,c in zip(p,C))
 lower=Q(2*sum(c*z for c,z in zip(C,dual)),10**6*scale)-Q(max(H.values()),scale**2)
 gap=upper-lower
 assert 0<=gap<Q(1,10**30)
 # Per-term |c - p_i*z_i| < 1e-15 at both the witness and every optimum.
 # Therefore |p_i-p_i^*| < 2e-12 and c/p_i^* <= z_i/(1-1e-12).
 cutoff=max(v for b,v in H.items()if b not in B)
 margin=lower-Q(cutoff*10**24,scale**2*(10**12-1)**2)
 assert margin>Q(1,500)
 assert Q(3961966001672,10**12)<lower<=upper<Q(3961966001673,10**12)
 # 36 positive coordinates, each forced by a term with a unique provider inside this face.
 for b in fixed:assert any([v for v in B if i in indices[v]]==[b]for i in indices[b])
 # All remaining terms are either constant or an indicator of <= 2 positions on the binary cube.
 # Check directly: five independent order-3/4 signs are in the kernel over all rows.
 sgn=lambda i,v:1 if bins[i][[0,2,3,5][v]]=='X'else -1
 D=[tuple(math.prod(sgn(i,j)for j in range(4)if j!=k)for k in range(5))for i in range(16)]
 for i in range(len(C)):
  assert all(sum(D[j][k]for j,b in enumerate(bins)if i in indices[b])==0 for k in range(5))
 assert all(sum(D[j][k]for j in range(16))==0 for k in range(5))
 assert all(sum(row[h]*row[k]for row in D)==16*(h==k)for h in range(5)for k in range(5))
 # Every pair cell is measured separately in the word list, never by the fixed part.
 for i,j in combinations(range(4),2):
  for a,b in product((1,-1),repeat=2):
   desired=[v for k,v in enumerate(bins)if sgn(k,i)==a and sgn(k,j)==b]
   assert any(desired==[s for s in B if h in indices[s]]for h in range(len(C)))
 # The 1 + 4 + 6 Walsh moments therefore differ by at most 8e-12 each.
 # A symmetric representative for the optimal 16 masses lies within 6e-12 per entry of w/N.
 res=enumerate_faces(D,w[-16:],N,[bins.index(b[3:]+b[:3]) for b in bins])
 # Construct a concrete 46-row near-optimal design with exactly the same exposure as the witness.
 extra=res.pop('weights');p0=res.pop('denom')
 U=[v*p0 for v in w[:36]]+extra
 assert len(U)==52 and min(U)>=0 and sum(v>0 for v in U)==46 and sum(U)==p0*N
 assert all(sum(v for b,v in zip(B,U)if i in indices[b])==p0*p[i]for i in range(len(C)))
 witness=dict(bases=[b for b,x in zip(B,U)if x],counts=[x for x in U if x],denom=N*p0)
 data=dict(cost_lower_floor_1e15=int(lower*10**15),cost_upper_ceil_1e15=math.ceil(upper*10**15),
           gap_lt='1e-30',slack_min_over_1e9=int(margin*10**9),positive_fixed=36,active_min=46,active_max=52,
           **res,near_optimal_example=witness)
 print({k:v for k,v in data.items()if k!='near_optimal_example'})
 return data
@lru_cache(None)
def det(M):
 if len(M)==1:return M[0][0]
 return sum(((-1)**i)*v*det(tuple(row[:i]+row[i+1:]for row in M[1:]))for i,v in enumerate(M[0])if v)
def enumerate_faces(D,w,N,perm):
 # A vertex of (w+kernel) intersected with the nonnegative orthant has five independent active constraints.
 stats=Counter();best=16;answer=None;zero_sets=Counter()
 for S in combinations(range(16),5):
  M=tuple(D[s]for s in S)
  den=abs(det(M))
  if not den:stats['dependent']+=1;continue
  # Coefficients for each row after setting the selected 5 coordinates to zero by the unique null shift.
  rows=[];weights=[];count=0;good=True
  for j in range(16):
   if j in S:weights.append(0);continue
   row=[0]*16;row[j]=den
   for h,s in enumerate(S):
    row[s]=-det(M[:h]+(D[j],)+M[h+1:])*(1 if det(M)>0 else -1)
   assert all(sum(k*t[v]for k,t in zip(row,D))==0 for v in range(5))
   value=sum(k*u for k,u in zip(row,w))
   radius=6*N*sum(map(abs,row))
   if 10**12*value < -radius:good=False;break
   if 10**12*value > radius:count+=1
   elif all(v+row[perm[h]]==0 for h,v in enumerate(row)):assert value==0
   else:raise AssertionError(('unresolved sign',S,j,str(value)))
   weights.append(value)
  if not good:stats['negative']+=1;continue
  stats[str(count)]+=1;zero_sets[tuple(i for i,t in enumerate(weights)if not t)]+=1
  if count<best:
   best=count;answer=dict(weights=weights,denom=den,example_zero_indices=S)
 assert sum(stats.values())==4368 and best==10
 return dict(counts_by_active_set=dict(stats),distinct_vertices=dict(Counter(16-len(q)for q in zero_sets)),minimal_zero_sets=[q for q in zero_sets if len(q)==6],**answer)
if __name__=='__main__':dump(folder/'exact-cost.json',goals())
