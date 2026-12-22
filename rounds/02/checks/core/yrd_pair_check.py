from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Check explicit counterfactuals. No assumption that the constructed masks are true maps."""
from yrd_overlap_check import *
def test(req,index):
 change,gaps,counts=thresholds();assert counts[index]==req
 outer=check('need-'+str(req))
 source=load(folder/f'pair-{req}.json')
 x,y=[set(z)for z in source['plans']]
 assert source['required']==req and all(sorted(v)==z for v,z in zip([x,y],source['plans']))
 assert len(x-y)>=req
 cases=[]
 for pt,q in zip([x,y],[50,60]):
  score,c,b,amount=calc(pt,10,q)
  optimal=solution(q,10)[0]
  cases.append(dict(n=len(pt),score=score,optimal=optimal,ratios=[100*u/v for u,v in zip(amount,total)],slack=score/optimal-1))
 xmax=max(F(z['score'],z['optimal'])-1 for z in cases)
 assert xmax>=F(outer['exact_lower'])
 # A fixed unknown mask: 800 shared cells plus req cells in X only.
 # At 25 ha per cell this is 200 km^2 in Y; non-tourism terms are fixed residuals.
 area=set(sorted(x&y)[:800]+sorted(x-y)[:req])
 t50,t60=map(lambda p:25*len(p&area),(x,y))
 gw=gaps[index];gross=4525000000 if index==0 else 4530000000
 assert t60==20000 and t50-t60==req*25
 incomes=[gross-t50*44400,gross-gw-t60*44400]
 assert min(incomes)>0
 margin=gw-(t50-t60)*change
 assert margin<0<gw-(t50-t60-25)*change
 data=dict(necessary=outer['min_relative_excess'],sufficient=float(xmax),exact_upper=str(xmax),only50=len(x-y),
   cases=cases,status=source['solver'],initial_delta_RMB=float(gw),final_delta_RMB=float(margin),areas_km2=[t50/100,t60/100],
   non_tourism_RMB=[float(t)for t in incomes],mask_ids=sorted(area))
 print(req,{k:z for k,z in data.items()if k!='mask_ids'})
 return data
if __name__=='__main__':
 val={str(z):test(z,i)for i,z in enumerate([1982,2343])}
 dump(folder/'pair-results.json',val)
