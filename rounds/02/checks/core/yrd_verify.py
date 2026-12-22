from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from yrd_check import *
def verify_distance(B1,B2,k):
 cert=load(folder/f'distance-{B1}-{B2}-{k}.json')
 diam=(B1==B2)
 assert cert['level']==k and cert['diameter']==diam
 scale=cert['scale']*SCALE
 assert type(scale) is int and scale>0
 links=cert['link']
 assert len(links)==len(ids) and all(type(u)is int and abs(u)<=scale for u in links)
 coeff=[(2,B1)] if diam else [(1,B1),(-1,B2)]
 v=-10000*sum(links) if diam else 0
 for (h,B),unit in zip(coeff,cert['units'],strict=True):
  assert unit['blm']==B
  mu=unit['mu'];lam=unit['lam']
  assert len(lam)==3 and all(type(t)is int and t>=0 for t in [mu]+lam)
  d={i:mu*(price[i]+B*fixed[i])-sum(z*g[i] for z,g in zip(lam,levels))+h*links[i-1] for i in ids}
  for ((i,j),weight),y in zip(pairs.items(),unit['flow'],strict=True):
   assert type(y)is int and abs(y)<=weight*B*mu
   d[i]+=y;d[j]-=y
  v+=5000*sum(z*t for z,t in zip(lam,total))-(10000+k)*mu*solution(50,B)[0]
  v+=10000*sum(d[i] if i in forced else min(0,d[i]) for i in ids)
 assert v==cert['lb_scaled']
 lower=math.ceil(F(v,10000*scale))
 if diam:return len(ids)-lower
 return lower
def verify_witness(k):
 rec=load(folder/f'witness-{k}.json')
 assert rec['level']==k
 x,y=[set(p) for p in rec['plans']]
 ub=solution(50,10)[0]
 scores=[calc(u,10)[0] for u in (x,y)]
 assert all(10000*sc<=(10000+k)*ub for sc in scores) and len(x^y)==rec['distance']
 return dict(lower=len(x^y),score_nano=scores)
def report_ball(extra=25):
 name=f'ball50-{extra}.json'
 plans=check_tree(name,extra=extra)
 ub,x=solution(50,10)
 assert len(plans)==len({frozenset(z)for z in plans})
 rows=[]
 for z in plans:
  sc,co,bd,am=calc(z,10)
  rows.append(dict(delta=sc-ub,deleted=sorted(x-z),added=sorted(z-x),cost=co,boundary=bd,coverage=[100*v/t for v,t in zip(am,total)]))
 rows.sort(key=lambda v:v['delta'])
 assert rows[0]['delta']==0 and rows[1]['delta']>0
 d=max(len(i^j) for i,j in itertools.combinations(plans,2))
 print('ball',len(rows),'diameter',d,'next',rows[1])
 result=dict(cap_extra=extra,scale=SCALE,diameter=d,plans=rows)
 dump(folder/'ball-results.json',result)
 return result
def maps():
 pts={B:solution(50,B)[1] for B in (1,10,100)}
 x=pts[10];ub=calc(x,10)[0]
 results=[]
 for B,y in pts.items():
  sc,co,bd,am=calc(y,B)
  lower,_,_,_=certify(50,B)
  v=dict(B=B,n=len(y),shared=len(x&y),added=len(y-x),lost=len(x-y),flips=len(x^y),jaccard=len(x&y)/len(x|y),objective=sc,cost=co,boundary=bd,LP_lower=float(lower/SCALE),coverage=[100*a/t for a,t in zip(am,total)],data_tolerances=[float(F(2*a,t)-1) for a,t in zip(am,total)],atB10=calc(y,10)[0],relative_excess10=calc(y,10)[0]/ub-1)
  results.append(v)
 important=[sum(2*(a-g[i])<t for i in x-forced)for a,t,g in zip(calc(x,10)[3],total,levels)]
 fragile=sum(any(2*(a-g[i])<t for a,t,g in zip(calc(x,10)[3],total,levels)) for i in x-forced)
 return dict(maps=results,intersection=len(set.intersection(*pts.values())),union=len(set.union(*pts.values())),optional=len(x-forced),fragile=fragile,fragile_each=important)
def main():
 check_tree()
 for B in (1,100):check_tree(f'tree50-b{B}.json',B)
 try:check_tree(mutate=True)
 except AssertionError:print('corruption detected')
 else:raise AssertionError('mutation missed')
 report_ball()
 data=maps()
 data['diameter']={k:dict(upper=verify_distance(10,10,k),**(verify_witness(k) if (folder/f'witness-{k}.json').exists()else {}))for k in [0,1,10,100]}
 data['cross']={B:{k:verify_distance(10,B,k)for k in [0,10]}for B in [1,100]}
 print(data['diameter'],data['cross'])
 dump(folder/'verified.json',data)
if __name__=='__main__':main()
