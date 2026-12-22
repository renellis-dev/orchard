from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Integer-only replay for the six stability thresholds. No LP dependencies."""
from yrd_check import *
T=folder/'stability'
def verify(kind):
 ob=load(T/f'{kind}.json')
 opt,X=solution(50,10)
 assert ob['kind']==kind and ob['base']==opt
 t=F(ob['num'],ob['den']);Q=ob['Q']
 assert type(Q)is int and Q>0 and 0<t and (t<1 or kind in ['rising','add'])
 # Worst common perturbation for every comparison to X, in original 10^-9 units.
 def shift(i):
  signed=1 if i in X else -1
  return dict(rising=price[i],falling=-price[i],sites=price[i]*signed,
    edge=10*fixed[i]*signed,all=(price[i]+10*fixed[i])*signed,add=SCALE*signed)[kind]
 def coeff(edge):
  i,j=edge
  if kind not in ('edge','all'):return 0
  return 10*pairs[edge]*(1 if (i in X)!=(j in X)else -1)
 def delta(Y):
  site=sum(shift(i)for i in Y)
  return site+sum(coeff(p)for p in pairs if (p[0]in Y)!=(p[1]in Y))
 def toward(v,inX):return math.ceil(v) if inX else math.floor(v)
 pu={i:price[i]+10*fixed[i]+toward(t*shift(i),i in X)for i in ids}
 edges={p:10*v+toward(t*coeff(p),(p[0]in X)!=(p[1]in X))for p,v in pairs.items()}
 assert min(edges.values())>=0
 def cost(Y):return sum(pu[i]for i in Y)+sum(v for (i,j),v in edges.items()if (i in Y)!=(j in Y))
 U=cost(X);assert U==ob['UB']
 orig=(0,pu,edges,total, {i:[2*g[i]for g in levels]for i in ids})
 free={i:{i}for i in ids-forced}
 stats=Counter();expected=set();ties=[]
 dx=delta(X)
 def finish(Y,base):
  assert cost(Y)==base
  if base>U:return
  val,money,boundary,amount=calc(Y,10)
  key=tuple(sorted(X^Y))
  assert key not in expected
  expected.add(key)
  exposure=dx-delta(Y);resid=val-opt-t*exposure
  assert 0<=resid and base-U<=resid
  if resid==0 and Y!=X:
   assert exposure>0 and t==F(val-opt,exposure)
   ties.append(dict(delete=sorted(X-Y),add=sorted(Y-X),score_gap=val-opt,
    cost_delta=money-sum(price[i]for i in X),exposure=exposure,
    coverage=[100*a/t for a,t in zip(amount,total)]))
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
 assert () in expected and len(ties)==1 and expected=={tuple(v)for v in ob['solutions']}
 print(kind,str(t),round(float(t),10),'B',10/(1+(1 if kind=='rising'else -1)*float(t))if kind in ('rising','falling')else '-',dict(stats),ties[0],flush=True)
 return dict(kind=kind,threshold=str(t),value=float(t),nodes=stats['nodes'],ties=ties)
def check():
 return [verify(kind)for kind in ['rising','falling','sites','edge','all','add']]
if __name__=='__main__':
 if len(sys.argv)>1:
  for file in sys.argv[1:]:verify(file)
 else:dump(T/'verified.json',check())
