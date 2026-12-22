from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Integer-only check of the effect of unknown, common, per-PU masks.
The loss is the number of units in the 50% solution but not in the 60% solution.
The area multiplier uses 0.25 km2 as an upper bound, not an area measurement.
"""
from yrd_check import *
def thresholds():
 s=load(folder/'value.json')['marks']
 assert s['left_bars'][5]==106.5 and s['left_ticks'][::4]==[66.5,529.5]
 h,t,z=[F(str(d))for d in (s['left_bars'][5],*s['left_ticks'][::4])]
 values=[20*(z+i-h-j)/(z+i-t-k)for i,k,j in itertools.product((-1,1),(-1,1),(-2,2))]
 gaps=[u*(a-b)/(100+a) for u,a,b in [(4525000000,F(19145,1000),max(values)),(4530000000,F(19150,1000),20*(z-h)/(z-t)),(4535000000,F(19155,1000),min(values))]]
 change=44400-F(6706000000,153000);count=[math.ceil(g/(25*change)) for g in gaps]
 assert count[:2]==[1982,2343]
 return change,gaps,count
def check(key):
 cert=load(folder/('loss-'+key+'.json'));mode,c=key.split('-');v=int(c)
 assert mode in ('cap','need')and type(cert['value'])is int and cert['value']==v and cert['kind']==mode
 gamma=cert['gamma'];p=cert['link']
 assert type(gamma)is int and gamma>0 and len(p)==len(ids)and all(type(t)is int and 0<=t<=gamma for t in p)
 base=-100*sum(gamma-u for u in p);cost=0
 for side,unit in zip((50,60),cert['units'],strict=True):
  assert unit['q']==side
  mu=unit['mu'];lam=unit['lam']
  assert len(lam)==3 and all(type(t)is int and t>=0 for t in lam+[mu])
  d={i:mu*(price[i]+10*fixed[i])-sum(z*g[i] for z,g in zip(lam,levels))-p[i-1]+int(side==60)*gamma for i in ids}
  for ((i,j),weight),flow in zip(pairs.items(),unit['flow'],strict=True):
   assert type(flow)is int and abs(flow)<=weight*10*mu
   d[i]+=flow;d[j]-=flow
  base+=side*sum(z*t for z,t in zip(lam,total))
  base+=100*sum(d[i] if i in forced else min(0,d[i])for i in ids)
  cost+=mu*solution(side,10)[0]
 assert cost>0
 # For every feasible pair, sum mu_j F_j - gamma * loss >= base/100.
 # The positive multipliers give an upper bound cost*(1+delta) on sum mu_j F_j.
 if mode=='cap':
  bound=(F(cost*(10000+v),10000)-F(base,100))/gamma
  assert abs(float(bound)+cert['lp'])<.02
  shift=math.floor(bound);change,gaps,_=thresholds()
  return dict(cap_bp=v,max_only50=shift,max_km2=shift/4,remaining_RMB=[float(g-change*25*shift)for g in gaps],exact_upper=str(bound))
 bound=(F(base,100)+v*gamma)/cost-1
 assert abs(float(bound)*10000-cert['lp'])<.02
 return dict(min_only50=v,min_relative_excess=float(bound),exact_lower=str(bound))
def main():
 change,gaps,count=thresholds()
 x,y=[solution(q,10)[1]for q in [50,60]]
 assert x<y and len(y-x)==1210
 out=dict(threshold_counts=count,release_gap_RMB=[float(u)for u in gaps],inclusion=True,only60=len(y-x),caps={},needs={})
 for key in sys.argv[1:]or ['cap-10','cap-100','cap-500','cap-1000','need-1982','need-2343']:
  rec=check(key);print(key,rec);out[key.split('-')[0]+'s'][key]=rec
 if not sys.argv[1:]:dump(folder/'loss-results.json',out)
if __name__=='__main__':main()
