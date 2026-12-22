from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Break-even threshold for a common tourism-rate change. Does not assume either area mask."""
from fractions import Fraction as F
v=load(r/'yrd/value.json')
def result():
 prod=F(9580000000*7,10*153000)
 rates={'listed':F(44400),'implied_from_6790m':F(6790000000,153000)}
 summary={}
 for name,old in rates.items():
  scenarios={}
  for case in ('lower','central','upper'):
   d=v[case];t=old-prod;gap=F(str(d['gap_RMB']));V=F(str(d['V50']))
   A=gap/(100*t)
   frac=(100*old*A)/V
   assert 0<frac<1
   # For any unknown, nonnegative other component, 0 <= tourism <= original V.
   assert 100*A*t==gap
   scenarios[case]=dict(threshold_km2=float(A),minimum_share_50=float(frac),RMB_per_ha_decrease=float(t))
  # A constant fraction of total value scales both terms without changing order.
  x=F(str(v['central']['V50']));y=F(str(v['central']['V60']))
  excess=(1-y/x)/(1-prod/old)
  assert abs(float(excess)-scenarios['central']['minimum_share_50'])<1e-12
  # explicit hypothetical unobserved masks; hold each published total fixed first
  examples=[]
  for a,b in [(600,700),(875,125),(700,700)]:
   assert min(x-100*a*old,y-100*b*old)>0
   margin=x-y-100*(a-b)*(old-prod)
   examples.append(dict(A50=a,A60=b,margin_RMB=float(margin)))
  assert examples[0]['margin_RMB']>0>examples[1]['margin_RMB']
  summary[name]=dict(scenarios=scenarios,illustrations=examples)
 return summary
if __name__=='__main__':
 data=result();dump(r/'yrd/masks.json',data)
 for name,z in data.items():print(name,z)
