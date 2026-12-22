from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))


"""Exact soft-threshold verifier. The optimizer is not imported or required."""
from yrd_check import *
def calibrations(target=50):
 # Isolated (all incident) unit costs. Double incidence across selected neighbors is intentional.
 c={i:price[i]+10*fixed[i]for i in ids}
 for (i,j),v in pairs.items():c[i]+=10*v;c[j]+=10*v
 out={}
 for k in ('column_locked_floor','all_locked_floor','ratio_from_empty','credit_only','locked_then_ratio','unit_cost_locked_floor'):
  rows=[]
  for g,t in zip(levels,total):
   lock=set() if k=='ratio_from_empty' else (forced if k=='all_locked_floor' else {i for i in forced if g[i]>0})
   amt=sum(g[i]for i in lock)
   fr=0 if k=='credit_only'else sum((price if k=='unit_cost_locked_floor' else c)[i]for i in lock)
   extra=0
   if k in ('credit_only','locked_then_ratio','ratio_from_empty'):
    for i in sorted((v for v in ids-lock if g[v]),key=lambda i:(F(c[i],g[i]),i)):
     if amt*100>=target*t:break
     amt+=g[i];fr+=c[i];extra+=1
    assert amt*100>=target*t
   rows.append(dict(locked=len(lock),extra=extra,amount=amt,FR=fr))
  out[k]=rows
 return out
def validate(target):
 assert target in (50,60)
 T=folder/'penalty'
 if target==60:T=T/'sixty'
 opt,X=solution(target,10)
 p_num,p_den=F(target,100).as_integer_ratio()
 totals=[p_num*v for v in total]
 def eval_plan(Y):
  val,_,_,amount=calc(Y,10,q=0)
  return val,[max(F(0),1-F(p_den*z,t)) for z,t in zip(amount,totals)]
 def verify(filename,P,targets,U=opt,viol=None):
  ob=load(T/filename)
  assert list(map(F,ob['scales']))==P and F(ob['base'])==U
  Q=ob['Q'];assert type(Q)is int and Q>0
  orig=(0,{i:price[i]+10*fixed[i] for i in ids},{p:10*v for p,v in pairs.items()},totals,{i:[p_den*g[i]for g in levels]for i in ids})
  dim=3+(viol is not None)
  if viol is not None:
   c,u,l,r0,A=orig
   orig=c,u,l,r0+[1-totals[viol]],{i:v+[-v[viol]] for i,v in A.items()}
  free={i:{i}for i in ids-forced}
  stats=Counter();ties=set()
  def finish(Y,base):
   value,miss=eval_plan(Y)
   assert value==base and (viol is None or miss[viol]>0)
   final=value+sum(p*q for p,q in zip(P,miss))
   stats['leaves']+=1
   assert final>=U
   if final==U:
    key=tuple(sorted(X^Y));assert key not in ties
    ties.add(key)
  def combine(state,new,sets):
   # re-index by the smallest representative. sets contains old representative IDs.
   c,u,L,r0,mat=state
   tag={v:p for p,gg in sets.items()for v in gg}
   assert not new&set(tag)
   M={i:[sum(mat[v][j]for v in gg)for j in range(dim)]for i,gg in sets.items()}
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
    assert viol is not None and sum(max(0,t[-1])for t in A.values())<rhs[-1];stats['impossible']+=1;return
   if tree is True:
    assert not unary;finish(inside,base);return
   pi,f=tree['l'],tree['f']
   assert len(pi)==dim and all(type(v)is int and v>=0 for v in pi)
   assert all(t*y<=p*Q for t,y,p in zip(totals,pi,P))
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
  assert stats['nodes']==ob['stats']['nodes'] and ties==set(map(tuple,ob['solutions']))==set(targets)
  return dict(file=filename,point=[str(t/SCALE)for t in P],stats=dict(stats),ties=[list(p)for p in sorted(ties)])
 flips=[(14911,15493),(14858,14911,15493,16565),(15493,16565)]
 if target==60:flips=[(15023,16280),(717,7748,10567,15366,16014,16280),(717,10567,16003,16280)]
 rows=[];C=[]
 for k in flips:
  Y=X.symmetric_difference(k)
  cost,qs=eval_plan(Y)
  assert cost<opt and not qs[1]
  d=opt-cost
  rows.append(dict(drop=sorted(X-Y),add=sorted(Y-X),gain=str(F(d,SCALE)),missing=[str(q)for q in qs],ppm=[float(q*10**6)for q in qs]))
  C.append((qs[0],qs[2],d))
 (a,zero,U),(z,b,V),(c,d,W)=C
 assert a>0 and b>0 and c>0 and d>0 and zero==z==0
 lo=U/a;hi=V/b
 gap=W-c*lo-d*hi
 assert gap>0
 points=[[lo,F(0),hi+gap/d],[lo+gap/c,F(0),hi]]
 checks=[verify('proof/joint%d.json'%i,P,[(),flips[2],flips[i]])for i,P in enumerate(points)]
 summary={};cal=calibrations(target)
 for k,entries in cal.items():
  fs=[F(t['FR'])for t in entries]
  thresholds=[z/(x*fs[0]+y*fs[2])for x,y,z in C]
  summary[k]=dict(rows=entries,FR_values=[float(f/SCALE)for f in fs],factor=str(max(thresholds)),factors=[float(t)for t in thresholds],slack=[float((fs[0]*x+fs[2]*y-z)/SCALE)for x,y,z in C])
 H=max(t/(x+y)for x,y,t in C)
 assert H==lo
 extras=[]
 for k,fl in ([] if target==60 else [('credit_only',flips[0]),('column_locked_floor',(1926,16582))]):
  P=[F(t['FR'])for t in cal[k]]
  Y=X.symmetric_difference(fl)
  val,loss=eval_plan(Y);paid=sum(p*q for p,q in zip(P,loss))
  best=val+paid
  if k=='credit_only':
   assert best<opt
   proofs=[verify('proof/credit.json',P,[fl],best)]
  else:
   assert best>opt and loss[0] and not loss[1]and not loss[2]
   proofs=[verify('proof/violate%d.json'%j,P,[fl]if j==0 else [],best,j)for j in range(3)]
  extras.append(dict(scenario=k,domain='all'if k=='credit_only'else 'violators',gap=str((best-opt)/SCALE),gap_value=float((best-opt)/SCALE),ppm=float((best-opt)*10**6/opt),paid=float(paid/SCALE),decrease=float((opt-val)/SCALE),drop=sorted(X-Y),add=sorted(Y-X),missing=[str(t)for t in loss],checked=proofs))
 # A second envelope. All violators are considered. Enforce failure in turn
 # of feature i by one integer unit or more. lambda2=0 and lambda3=16 million.
 menu=[flips[0],(1926,16582),(14858,15200),(1926,6537,6538,6539,6540,15380)]
 if target==60:menu=[flips[0],(717,5511,7748,10567,15366,16280)]
 M=10**6
 affine=[];maps=[]
 for t in menu:
  Y=X.symmetric_difference(t)
  val,miss=eval_plan(Y)
  assert miss[0]>0 and not miss[1] and not miss[2]
  affine.append((val-opt,miss[0]))
  maps.append(dict(drop=sorted(X-Y),add=sorted(Y-X),offset=str(F(val-opt,SCALE)),slope=str(miss[0]),ppm=float(miss[0]*M)))
 domain=[lo]+[(b-a)/(u-v)for (a,u),(b,v)in zip(affine,affine[1:])]+[F(200*M*SCALE)]
 assert domain==sorted(set(domain)) and points[0][2]<16*M*SCALE
 envelope=[]
 for i,x in enumerate(domain):
  vals=[a+b*x for a,b in affine]
  winning=[j for j,v in enumerate(vals)if v==min(vals)]
  assert winning==[j for j in (i-1,i)if 0<=j<len(menu)]
  g=min(vals)
  if not i:
   # The first endpoint follows from joint0: increasing lambda3 strictly
   # eliminates the joint-deficit tie, leaving only the first rival.
   assert g==0
   trees=[]
  else:
   assert g>0
   P=[x,F(0),F(16*M*SCALE)]
   trees=[verify('wide/fan%d-%d.json'%(i,j),P,[]if j else [menu[q]for q in winning],opt+g,j)for j in range(3)]
  envelope.append(dict(lambda1=str(x/SCALE),value=float(x/SCALE),gap=str(g/SCALE),ppm=float(g*M/opt),ties=winning,trees=trees))
 for k,h in summary.items():
  x,_,z=[F(t['FR'])for t in cal[k]]
  if lo<=x<=domain[-1] and z>=16*M*SCALE:
   vals=[a+b*x for a,b in affine]
   g=min(vals)
   h.update(gap=str(g/SCALE),gap_value=float(g/SCALE),ppm=float(g*M/opt),ties=[j for j,v in enumerate(vals)if v==g])
 # Strict threshold to exclude every deficient map within these scores.
 limits=[]
 for ppm in (1,5,10):
  point=max((F(opt*ppm,M)-u)/v for u,v in affine)
  if lo<=point<=domain[-1]:
   limits.append(dict(ppm=ppm,strict_above=str(point/SCALE),value=float(point/SCALE)))
 return dict(alternate=extras,base=opt,scale=SCALE,n=len(X),rivals=rows,uniform=str(H/SCALE),axes=[str(v/SCALE) for v in (lo,hi)],deficit_at_axes=str(gap/SCALE),checked=checks,scenarios=summary,lines=maps,breaks=envelope,limits=limits)
def evaluate(d,weights):
 """Given effective weights in original score units, compute exact slacks and certified gap."""
 assert len(weights)==3 and min(map(F,weights))>=0
 u,v,z=map(F,weights)
 slacks=[sum(a*F(b)for a,b in zip((u,v,z),h['missing']))-F(h['gain']) for h in d['rivals']]
 state='all optimizers feasible' if min(slacks)>0 else ('no feasible optimizer' if min(slacks)<0 else 'feasible and deficient optimizers tie')
 ans=dict(slack=list(map(str,slacks)),status=state)
 if F(d['axes'][0])<=u<=200000000 and z>=16000000:
  values=[F(h['offset'])+u*F(h['slope'])for h in d['lines']]
  g=min(values);assert g>=0
  ans.update(gap=str(g),relative=str(g*d['scale']/d['base']),maps=[i for i,v in enumerate(values)if v==g])
 return ans
def compare(d):
 a=d['50'];b=d['60']
 margins=[evaluate(b,p['point'])['slack']for p in a['checked']]
 assert min(F(v)for row in margins for v in row)>0
 assert min(F(v)for v in evaluate(a,b['checked'][0]['point'])['slack'])<0
 assert F(b['breaks'][1]['lambda1'])<F(a['breaks'][0]['lambda1'])
 baseA,baseB=[F(t['base'],t['scale'])for t in (a,b)]
 x=a['lines'][0];y=b['lines'][1]
 assert min(F(h['slope'])*baseB for h in a['lines'])>F(y['slope'])*baseA
 join=(F(y['offset'])*baseA-F(x['offset'])*baseB)/(F(x['slope'])*baseB-F(y['slope'])*baseA)
 assert F(a['breaks'][0]['lambda1'])<join<F(a['breaks'][1]['lambda1'])
 test=[join,0,16000000]
 rel=evaluate(a,test)['relative']
 assert rel==evaluate(b,test)['relative']
 return dict(slack60at50=margins,cross=str(join),relative=rel)
def run():
 d={str(q):validate(q)for q in (50,60)}
 d['comparison']=compare(d)
 return d
if __name__=='__main__':
 if len(sys.argv)>1:
  if len(sys.argv)!=5 or sys.argv[1] not in ('50','60'):sys.exit('target lambda1 lambda2 lambda3')
  q=sys.argv[1];d=validate(int(q))
  assert d==load(folder/'penalty/results.json')[q]
  weights=list(map(F,sys.argv[2:]))
  if min(weights)<0:sys.exit('use non-negative weights')
  answer=evaluate(d,weights)
  print(answer['status'])
  print('Three slacks, approximate:',[float(F(s)) for s in answer['slack']])
  if 'gap'in answer:
   print('Nearest deficient solution(s), one-based rows:',[v+1 for v in answer['maps']])
   print('Gap %.10f, or %.9f ppm.'%(float(F(answer['gap'])),float(F(answer['relative'])*10**6)))
  else:print('Point outside the additional gap calculation. The feasibility test still applies.')
 else:
  result=run()
  assert result==load(folder/'penalty/results.json')
  for q in ('50','60'):
   d=result[q]
   print('PASS. %s%%. Uniform threshold %.8f. %d gap pieces. Floor gap %.9f ppm.'%(q,float(F(d['uniform'])),len(d['lines']),d['scenarios']['column_locked_floor']['ppm']))
  print('PASS. Cross-target containment and crossing verified.')
