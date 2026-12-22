from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from yrd_check import *
def main():
 ub,reference=solution(50,10)
 results=[]
 for q in [40,49.5,50,50.05,50.5,51,60]:
  check_tree('tree50.json' if q==50 else f'fraction-{q}.json',10,q=q)
  score,y=solution(q,10);sc,c,b,a=calc(y,10,q);assert sc==score
  vals=dict(target=q,cost_nano=c,boundary_nano=b,score_nano=sc,count=len(y),only_nominal=len(reference-y),only_here=len(y-reference),flips=len(y^reference),relative_cost=score/ub-1,ratios=[100*v/t for v,t in zip(a,total)])
  if q>=50:
   eps=F(str(q))/50-1
   assert all((1-eps)*v>=(1+eps)*(t-v)for v,t in zip(a,total))
  print(q,vals['flips'],vals['relative_cost'])
  results.append(vals)
 dump(folder/'response.json',results)
if __name__=='__main__':main()
