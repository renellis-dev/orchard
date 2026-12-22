from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Exact geometry and proof replay for all coefficients in a box.
Re-reads the original tables. No optimizer or numerical packages.
"""
from yrd_check import *
import itertools
T=folder/'stability/region'
opt,X=solution(50,10)
_,cash,_,sums=calc(X,10)
emax=min(F(2*u,t)-1 for u,t in zip(sums,total))
def cut(Y):
 assert forced<=Y<=ids
 z=X^Y
 unary=sum(price[i]for i in z)
 perimeter=10*(sum(fixed[i]for i in z)+sum(v for (i,j),v in pairs.items()if(i in z)!=(j in z)))
 cost=sum(price[i]for i in Y)
 score=cost+10*(sum(fixed[i]for i in Y)+sum(v for (i,j),v in pairs.items()if(i in Y)!=(j in Y)))
 return score-opt,cost-cash,-unary,-perimeter
def val(row,p):return sum(a*b for a,b in zip(row,(1,*p)))
def coordinates(rows):
 # exact Gauss-Jordan, also detects a non-isolated intersection
 A=[[F(z)for z in (*row[1:],-row[0])]for row in rows]
 for i in range(3):
  k=next((j for j in range(i,3)if A[j][i]),None)
  if k is None:return
  A[i],A[k]=A[k],A[i]
  A[i]=[x/A[i][i]for x in A[i]]
  for j in range(3):
   if i!=j:A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
 return tuple(row[-1]for row in A)
def all_points(cuts):
 assert all(row[0]>0 and row[2]<=0 and row[3]<=0 for row in cuts)
 # Two opposite nonzero cost slopes bound the first variable; positive exposures bound the two others.
 assert min(f[1]for f in cuts)<0<max(f[1]for f in cuts)
 assert min(f[2]for f in cuts)<0 and min(f[3]for f in cuts)<0
 lines=[*cuts,(0,0,1,0),(0,0,0,1)]
 out=set()
 for triple in itertools.combinations(lines,3):
  p=coordinates(triple)
  if p is not None and all(val(c,p)>=0 for c in lines):out.add(p)
 assert len(out)>=4
 return sorted(out)
def audit(ob,p,eps):
 assert list(map(F,ob['point']))==list(p)and F(ob['eps'])==eps
 assert ob['base']==opt
 Q=ob['Q'];assert type(Q)is int and Q>0
 s,u,v=p
 assert 0<=u<1+s and 0<=v<1
 def unary(i):
  sign=1 if i in X else -1
  raw=price[i]*(1+s+sign*u)+10*fixed[i]*(1+sign*v)
  return math.ceil(raw)if sign>0 else math.floor(raw)
 def edge(q):
  i,j=q;w=10*pairs[q]
  if (i in X)!=(j in X):return math.ceil(w*(1+v))
  return math.floor(w*(1-v))
 pu={i:unary(i)for i in ids};edges={q:edge(q)for q in pairs}
 assert min(edges.values())>=0
 def cost(Y):return sum(pu[i]for i in Y)+sum(v for (i,j),v in edges.items()if (i in Y)!=(j in Y))
 U=cost(X);assert U==ob['UB']
 rhs=[math.ceil(z*(1-eps))for z in total]
 orig=(0,pu,edges,rhs,{i:[2*g[i]for g in levels]for i in ids})
 free={i:{i}for i in ids-forced}
 stats=Counter();expected=set();ties=[]
 def finish(Y,base):
  assert cost(Y)==base
  if base>U:return
  assert all(2*sum(g[i]for i in Y)>=t for g,t in zip(levels,rhs))
  key=tuple(sorted(X^Y))
  assert key not in expected
  expected.add(key)
  residual=val(cut(Y),p)
  assert 0<=residual and base-U<=residual
  if Y!=X and not residual:ties.append(key)
 def combine(state,new,sets):
  # re-index by the smallest representative. sets contains old representative IDs.
  c,u,L,r0,mat=state
  tag={v:p for p,gg in sets.items()for v in gg}
  assert not new&set(tag)
  M={i:[sum(mat[v][j]for v in gg)for j in range(3)]for i,gg in sets.items()}
  r1=[x-sum(mat[v][j]for v in new)for j,x in enumerate(r0)]
  w={i:sum(u[v]for v in gg)for i,gg in sets.items()}
  c+=sum(u[i]for i in new);E=Counter()
  for (i,j),v in L.items():
   a=tag.get(i);b=tag.get(j)
   if a is None and b is None:c+=v*((i in new)!=(j in new));continue
   if b is None or a is None:
    p=b if a is None else a
    t=i if a is None else j
    if t in new:c+=v;w[p]-=v
    else:w[p]+=v
   elif a!=b:E[min(a,b),max(a,b)]+=v
  return c,w,E,r1,M
 def descend(state,tree,depth,inside,members):
  stats['nodes']+=1;stats['depth']=max(stats['depth'],depth)
  base,unary,links,rhs,A=state
  if tree is False:
   assert any(sum(max(0,z[h])for z in A.values())<t for h,t in enumerate(rhs));return
  if tree is True:
   assert not unary and all(v<=0 for v in rhs);finish(inside,base);return
  pi,f=tree['l'],tree['f']
  assert len(pi)==3 and all(type(v)is int and v>=0 for v in pi)
  d={i:Q*u-sum(z*mult for z,mult in zip(A[i],pi))for i,u in unary.items()};arcs=[]
  for ((i,j),w),u in zip(sorted(links.items()),f,strict=True):
   cost=Q*w;assert type(u)is int and -cost<=u<=cost
   d[i]+=u;d[j]-=u;arcs.extend([(i,j,cost-u),(j,i,cost+u)])
  low=base*Q+sum(v*y for v,y in zip(rhs,pi))+sum(min(0,v)for v in d.values())
  room=U*Q-low
  if room<0:stats['bound']+=1;return
  results=shrink({i:{i}for i in unary},set(),d,arcs,room)
  if results is None:stats['contradiction']+=1;return
  take,gg=results
  def childstep(sel,G,target):
   newly=inside.union(*(members[i]for i in sel))
   out={i:set().union(*(members[j]for j in part))for i,part in G.items()}
   descend(combine(state,sel,G),target,depth+1,newly,out)
  if 'r' in tree:
   assert len(gg)<len(unary)
   childstep(take,gg,tree['r']);return
  pivot=tree['pivot'];assert pivot in unary
  which=next((k for k,T in gg.items()if pivot in T),None)
  for v in [0,1]:
   child=tree[str(v)]
   if which is None:
    if bool(v)!=(pivot in take):assert child=='reject';continue
    sel,G=take,gg
   else:
    G=gg.copy();h=G.pop(which);sel=take|h if v else take
   childstep(sel,G,child)
 descend(combine(orig,forced,free),ob['tree'],0,forced,free)
 assert stats['nodes']==ob['stats']['nodes']
 assert () in expected and expected=={tuple(v)for v in ob['solutions']}
 return dict(nodes=stats['nodes'],ties=sorted(ties))
def deficit(Y):return max(1-F(2*sum(g[i]for i in Y),t)for g,t in zip(levels,total))
def rightbefore(d,test):
 assert 0<=test<d
 # Strict y > threshold is equivalent to y >= floor(threshold)+1, even at integral values.
 assert [math.floor(t*(1-d))+1 for t in total]==[math.ceil(t*(1-test))for t in total]
def readproof(name):
 assert re.fullmatch('[0-9a-f]{14}[.]json',name)
 return load(T/name)
def check(verbose=True):
 contact=load(T/'threshold.json')
 expiry=F(contact['eps']);z=F(contact['drop'])
 y=X^set(contact['diff'])
 assert forced<=y<=ids and 0<expiry==deficit(y)<emax
 assert tuple(contact['plane'])==cut(y) and cut(y)[0]<0 and cut(y)[1:3]==(0,0)
 rightbefore(expiry,z)
 original=audit(readproof(contact['file']),(F(0),)*3,z)
 assert not original['ties']
 if verbose:print('first challenger',str(expiry),float(expiry)*1e6,'ppm',sorted(X-y),sorted(y-X),flush=True)
 out=[];last=F(0)
 for layer in load(T/'layers.json'):
  left,right,eps=[F(layer[key])for key in ('start','end','test')]
  assert last==left<right<=expiry
  rightbefore(right,eps)
  inequalities={}
  for item in layer['active']:
   key=tuple(item['diff']);Z=X^set(key)
   assert key==tuple(sorted(X^Z))and deficit(Z)<=left
   v=cut(Z);assert tuple(item['plane'])==v
   inequalities[v]=key
  points=all_points(inequalities);proofs=[]
  # Small nominal score changes cannot favor a different solution even for relaxed quotas.
  # Positivity at (0,0,0) from the preceding audit also excludes a global tied plane.
  for p,item in zip(points,layer['points'],strict=True):
   assert tuple(map(F,item['coords']))==p
   cert=audit(readproof(item['file']),p,eps)
   assert all(key in cert['ties']for row,key in inequalities.items()if val(row,p)==0)
   proofs.append(cert)
  for item in layer['active']:
   indexes=[i for i,p in enumerate(points)if not val(item['plane'],p)]
   assert indexes==item['tight'] and len(indexes)>=3
  last=right
  lower=min(p[0]for p in points);upper=max(p[0]for p in points)
  pure=[min(F(g,-x) for g,d,a,b in inequalities if (x:=(a,b,a+b)[col])<0)for col in range(3)]
  summary=dict(start=left*1000000,end=right*1000000,facets=len(inequalities),vertices=len(points),
    lower_B=10/(1+upper),upper_B=10/(1+lower),sites=pure[0],edges=pure[1],both=pure[2],
    nodes=sum(p['nodes']for p in proofs))
  if verbose:print('region',*(round(float(x),10)for x in summary.values()),flush=True)
  out.append({k:str(v)if type(v)is F else v for k,v in summary.items()})
 assert last==expiry
 return dict(contact=str(expiry),feasible=str(emax),threshold=original,regions=out)
if __name__=='__main__':dump(T/'verified.json',check())
