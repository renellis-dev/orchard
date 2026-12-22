from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
"""Stand-alone integer verifier of the conditional Yellow River Delta calculations.
No imports from any of the optimization programs. Reads the .dat members of the public ZIP, proof trees and points.
Use python rounds/02/verify.py wetland. All site IDs are one-based here.
"""
from decimal import Decimal
from fractions import Fraction as F
if not __debug__:raise RuntimeError("assertions required")
folder=r/'yrd'
raw=ROOT/'cases/wetlands/data'
SCALE=10**9
def units(v):
 a=Decimal(v)*SCALE
 assert a==int(a) and a>=0
 return int(a)
def tab(k):
 return list(csv.DictReader(io.StringIO((raw/(k+'.dat')).read_text(encoding='ascii'))))
pu=tab('pu')
assert len(pu)==16941 and {p['status'] for p in pu}=={'0','2'}
price={int(p['id']):units(p['cost']) for p in pu}
forced={int(p['id']) for p in pu if p['status']=='2'}
ids=set(price)
assert ids==set(range(1,16942)) and len(forced)==3813
fixed=Counter();pairs={}
for v in tab('bound'):
 i,j=int(v['id1']),int(v['id2']);q=units(v['boundary'])
 assert i<=j and i in ids and j in ids
 if i==j:fixed[i]+=q
 else:
  assert (i,j) not in pairs
  pairs[i,j]=q
levels=[Counter(),Counter(),Counter()]
for rec in tab('puvspr'):
 i=int(rec['id']);k=int(rec['species'])-1
 assert i in ids and 0<=k<=2 and i not in levels[k]
 levels[k][i]=units(rec['amount'])
total=[sum(g.values()) for g in levels]
assert len(pairs)==25354 and len(fixed)==10958
def calc(selected,B,q=50):
 assert forced<=selected<=ids
 amounts=[sum(g[i] for i in selected) for g in levels]
 assert all(a*100>=F(str(q))*maxi for a,maxi in zip(amounts,total))
 val=sum(price[i] for i in selected)
 border=sum(fixed[i] for i in selected)+sum(p for (i,j),p in pairs.items() if (i in selected)!=(j in selected))
 return val+B*border,val,border,amounts
def solution(q,B,src=None):
 point=load(src or folder/f'plan{q}_{B}.json');X=set(point['ids'])
 assert point['ids']==sorted(X) and len(X)==point['count'] and all(type(i) is int for i in X)
 result=calc(X,B,q)
 assert result[3]==point['amounts'] and abs(result[0]/SCALE-point['score'])<1e-6
 return result[0],X
def certify(q,B):
 proof=load(folder/f'bound{q}_{B}.json')
 assert proof['blm']==B and proof['q']==q
 q=F(str(q))
 pi,H=proof['lam'],proof['H']
 assert len(pi)==3 and all(type(v)is int and v>=0 for v in pi)
 red={i:H*(price[i]+B*fixed[i])-sum(v*g[i] for g,v in zip(levels,pi)) for i in ids}
 arcs=[]
 for ((i,j),c),v in zip(pairs.items(),proof['flow'],strict=True):
  p=H*B*c
  assert type(v)is int and abs(v)<=p
  red[i]+=v;red[j]-=v
  arcs.extend(((i,j,p-v),(j,i,p+v)))
 floor=sum(value if i in forced else min(0,value) for i,value in red.items())
 low=F(floor*100+sum(v*q*c for v,c in zip(pi,total)),100*H)
 return low,red,arcs,H
def reach(vertices,graph):
 seen=set(vertices);queue=list(seen)
 while queue:
  u=queue.pop()
  for v in graph[u]:
   if v not in seen:seen.add(v);queue.append(v)
 return seen
def shrink(groups,pin,d,arcs,gap):
 # Exclusion of any cut term individually greater than the whole budget.
 inside=set(pin)|{i for i in groups if d[i]<-gap}
 outside={i for i in groups if i not in pin and d[i]>gap}
 graph=defaultdict(list);back=defaultdict(list)
 for i,j,val in arcs:
  if val>gap:graph[i].append(j);back[j].append(i)
 yes=reach(inside,graph);no=reach(outside,back)
 if yes&no:return None
 rest=set(groups)-yes-no
 # Kosaraju's two passes, with an explicit stack.
 seen=set();order=[]
 for v in rest:
  if v in seen:continue
  stack=[v]
  while stack:
   i=stack.pop()
   if i<0:order.append(-i);continue
   if i in seen:continue
   seen.add(i);stack.append(-i);stack.extend(j for j in graph[i] if j in rest and j not in seen)
 blocks={};used=set()
 for root in reversed(order):
  if root in used:continue
  part=set();stack=[root]
  while stack:
   node=stack.pop()
   if node in used:continue
   used.add(node);part.update(groups[node]);stack.extend(j for j in back[node] if j in rest and j not in used)
  blocks[min(part)]=part
 assert used==rest
 must=set()
 for i in yes:must.update(groups[i])
 return must,blocks
def build(must,groups,B,q=50):
 proportion=F(str(q))/100
 mult=proportion.denominator;top=proportion.numerator
 tag={k:k2 for k2,block in groups.items() for k in block}
 assert len(tag)==sum(map(len,groups.values())) and not (must&set(tag)) and forced<=must
 cost=sum(price[i]+B*fixed[i] for i in must)
 unary={i:sum(price[j]+B*fixed[j] for j in members) for i,members in groups.items()}
 links=Counter()
 for (i,j),v in pairs.items():
  w=B*v;u=tag.get(i);k=tag.get(j)
  if u is None and k is None:cost+=w*((i in must)!=(j in must))
  elif u is None or k is None:
   node=u or k
   if (j if k is None else i) in must:unary[node]-=w;cost+=w
   else:unary[node]+=w
  elif u!=k:links[min(u,k),max(u,k)]+=w
 req=[top*t-mult*sum(g[i] for i in must) for t,g in zip(total,levels)]
 A={i:[mult*sum(g[j] for j in part) for g in levels] for i,part in groups.items()}
 return cost,unary,links,req,A
def check_tree(name='tree50.json',B=10,mutate=False,extra=0,q=50):
 proof=load(folder/name);ub,X=solution(q,B);assert proof['score']==ub and proof.get('extra',0)==extra
 cap_score=ub+extra*SCALE
 Q=proof['Q'];assert type(Q)is int and Q>=1
 low,d,arcs,H=certify(q,B)
 gap=proof['cutoff']*SCALE
 assert cap_score-low<=gap and type(H)is int and H>0
 result=shrink({k:{k} for k in ids},forced,d,arcs,gap*H)
 assert result is not None
 must,blocks=result
 stats=Counter();winners=[]
 def descend(node,must,groups,depth=0):
  stats['nodes']+=1;stats['depth']=max(stats['depth'],depth)
  cost,unary,links,req,A=build(must,groups,B,q)
  if node=='infeasible':
   assert any(sum(row[k] for row in A.values())<v for k,v in enumerate(req));stats['infeasible']+=1;return
  if node=='test':
   assert not groups and all(z<=0 for z in req)
   assert cost==calc(must,B,q)[0] and cost>=ub
   if cost<=cap_score:winners.append(must)
   stats['tested']+=1;return
  lam=node['l'];assert len(lam)==3 and all(type(t)is int and t>=0 for t in lam)
  d={i:unary[i]*Q-sum(a*v for a,v in zip(A[i],lam)) for i in groups}
  arcs=[]
  for ((i,j),weight),f in zip(sorted(links.items()),node['f'],strict=True):
   cap=Q*weight;assert type(f)is int and -cap<=f<=cap
   d[i]+=f;d[j]-=f;arcs.extend(((i,j,cap-f),(j,i,cap+f)))
  bound=cost*Q+sum(min(v,0)for v in d.values())+sum(k*p for k,p in zip(req,lam))
  available=cap_score*Q-bound
  if available<0:stats['cut']+=1;return
  contracted=shrink(groups,set(),d,arcs,available)
  if contracted is None:stats['contradiction']+=1;return
  if 'r' in node:
   new,newgroups=contracted;assert len(newgroups)<len(groups)
   stats['shrink']+=1;descend(node['r'],must|new,newgroups,depth+1)
  else:
   pivot=node['pivot'];assert pivot in groups
   both=groups.copy();take=both.pop(pivot)
   stats['split']+=1
   descend(node['0'],must,both,depth+1)
   descend(node['1'],must|take,both,depth+1)
 if mutate:proof['tree']['f'][0]=10**60
 descend(proof['tree'],must,blocks)
 assert len(winners)>=1 and X in winners
 assert extra>0 or len(winners)==1
 print('tree',q,B,'score',ub,'winners',len(winners),dict(stats))
 return winners
