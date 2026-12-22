from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
"""Independent verifier of fractional Hamming centers by exact integer cuts.
Reads the original ZIP and certificates. No LP, graph library or solver needed."""
from yrd_check import *
T=folder/'diameter'
def verify(proof_path):
 ob=load(proof_path)
 opt,X=solution(50,10);U=opt*(10000+ob['level'])//10000
 assert opt==ob['base']
 den=ob['scale'];target=ob['goal'];Q=ob['Q']
 assert all(type(v)is int and v>0 for v in [den,target,Q,ob['level']])and SCALE%den==0
 q={i:int(i in X)*den for i in ids}
 for h,x in ob['relative']:
  assert h in ids and type(x)is int and 0<=x<=den
  q[h]=x
 bonus={h:(den-2*v)*(SCALE//den)for h,v in q.items()}
 lim=(target-sum(q.values()))*(SCALE//den)
 low,d,arcs,H=certify(50,10)
 gap=ob['cutoff']*SCALE
 assert U-low<=gap
 must,groups=shrink({k:{k}for k in ids},forced,d,arcs,gap*H)
 cost,unary,links,req,A=build(must,groups,10)
 req.append(lim-sum(bonus[i]for i in must))
 for i,part in groups.items():A[i].append(sum(bonus[v]for v in part))
 stats=Counter()
 def combine(state,new,sets):
  # re-index by the smallest representative. sets contains old representative IDs.
  c,u,L,r0,mat=state
  tag={v:p for p,gg in sets.items()for v in gg}
  assert not new&set(tag)
  M={i:[sum(mat[v][j]for v in gg)for j in range(4)]for i,gg in sets.items()}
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
 def descend(state,tree,depth):
  stats['nodes']+=1;stats['depth']=max(stats['depth'],depth)
  base,unary,links,rhs,A=state
  if tree is False:
   assert any(sum(max(0,z[h])for z in A.values())<t for h,t in enumerate(rhs));return
  if tree is True:
   assert not unary and base>U;return
  if 'dual' in tree:
   y=tree['dual'];assert len(y)==4 and all(type(v)is int and v>=0 for v in y)
   assert sum(v*p for v,p in zip(rhs,y))>sum(max(0,sum(v*p for v,p in zip(z,y)))for z in A.values())
   return
  pi,f=tree['l'],tree['f']
  assert len(pi)==4 and all(type(v)is int and v>=0 for v in pi)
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
  if 'r' in tree:
   assert len(gg)<len(unary)
   descend(combine(state,take,gg),tree['r'],depth+1);return
  pivot=tree['pivot'];assert pivot in unary
  which=next((k for k,T in gg.items()if pivot in T),None)
  for v in [0,1]:
   child=tree[str(v)]
   if which is None:
    if bool(v)!=(pivot in take):assert child=='reject';continue
    sel,G=take,gg
   else:
    G=gg.copy();h=G.pop(which);sel=take|h if v else take
   descend(combine(state,sel,G),child,depth+1)
 descend((cost,unary,links,req,A),ob['tree'],0)
 assert stats['nodes']==ob['stats']['nodes']
 upper=2*(target-1)//den
 print('cover',ob['level'],(target-1)/den,'diameter <=',upper,dict(stats),flush=True)
 return dict(level=ob['level'],num=target-1,den=den,upper=upper,nodes=stats['nodes'])
if __name__=='__main__':
 for s in sys.argv[1:]:verify(T/s)
