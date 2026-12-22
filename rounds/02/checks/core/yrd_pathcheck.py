from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Replay the staircase and worst-case regret without an optimizer."""
from yrd_regioncheck import *
folder2=folder/'stability/path'
pu={i:price[i]+10*fixed[i]for i in ids}
edges={k:10*w for k,w in pairs.items()}
free={i:{i}for i in ids-forced}
def step(ob,eps):
 assert ob['base']==opt and F(ob['eps'])==eps
 Q,U=ob['Q'],ob['UB'];assert type(Q)is int and Q>0 and type(U)is int and U>0
 rhs=[math.ceil(z*(1-eps))for z in total]
 orig=(0,pu,edges,rhs,{i:[2*g[i]for g in levels]for i in ids})
 stats=Counter();expected=set()
 def finish(Y,base):
  if base>U:return
  key=tuple(sorted(X^Y))
  assert forced<=Y<=ids and key not in expected
  assert base==U==opt+cut(Y)[0] and deficit(Y)<=eps
  expected.add(key)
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
  ub=tree.get('cutoff',U)
  assert type(ub)is int and ub>=U
  room=ub*Q-low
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
 assert len(expected)==1 and expected=={tuple(v)for v in ob['solutions']}
 return U-opt,next(iter(expected)),stats['nodes']
def check():
 steps=load(folder2/'curve-100.json');upper=F(1,10000)
 prev=None;data=[];nodes=0
 for i,record in enumerate(steps):
  ep=F(record['at']);low=F(record['lowest'])
  if i==0:assert ep==upper
  else:
   assert low<prev
   rightbefore2(prev,ep)
  assert re.fullmatch('[a-f0-9]{14}[.]json',record['file'])
  delta,d,count=step(load(folder2/record['file']),ep)
  nodes+=count
  z=X^set(d)
  assert delta==record['delta'] and list(d)==record['diff'] and record['count']==1
  assert low==deficit(z)<=ep
  if i:assert data[-1]['delta']<delta
  data.append(dict(least_allowance=str(low),minimum_ppm=float(low*10**6),
       target_max=float(50*(1-low)),count=len(z),removed=sorted(X-z),added=sorted(z-X),delta=delta,score_extra=delta/SCALE))
  prev=low
  if (i+1)%10==0:print('steps',i+1,nodes,flush=True)
 assert prev<=-upper
 def chosen(e):
  for i,d in enumerate(data):
   if F(d['least_allowance'])<=e:return i,d
  raise AssertionError
 zero=chosen(F(0))
 assert zero[1]['delta']==0 and not zero[1]['added'] and not zero[1]['removed']
 peaks=[]
 for pp in [F(z)for z in (0,1,2,3,4,5,8,9,10,20,25,50,75,100)]+[F(10**6)*emax]:
  e=pp/10**6
  i,x=chosen(-e);j,y=chosen(e)
  cost=x['delta'];regret=cost-y['delta']
  peaks.append(dict(ppm=float(pp),robust=i,optimistic=j,insurance=cost/SCALE,
      max_regret=regret/SCALE,relative_ppm=10**6*regret/(opt+y['delta'])))
 print('curve validated',nodes,len(data),peaks[-2:],flush=True)
 return dict(nodes=nodes,steps=data,at_zero=zero[0],samples=peaks)
def rightbefore2(d,test):
 assert d>test
 assert [math.floor(t*(1-d))+1 for t in total]==[math.ceil(t*(1-test))for t in total]
if __name__=='__main__':dump(folder2/'verified.json',check())
