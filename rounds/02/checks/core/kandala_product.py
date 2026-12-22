from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Second route to variance on every computational basis state. Integer and rational arithmetic."""
from fractions import Fraction as Q
from itertools import product
folder=r/'kandala'
def run():
 t=load(folder/'terms.json')['items']['6']
 M=t['coefficients_millionths']
 q=load(folder/'sets.json');a=load(folder/'designs.json');g=load(folder/'exact-cost.json')['near_optimal_example']
 def coeffs(x):
  if type(x)==list:return [(Q(1,len(x)),{s:Q(len(x)*M[s],10**6) for s in row})for row in x]
  z=Q(1,sum(x['counts']))
  hits=[[s for s in M if all(p=='I'or p==b for p,b in zip(s,B))]for B in x['bases']]
  inv={s:Q(M[s],10**6)/sum(i*z for i,ss in zip(x['counts'],hits)if s in ss)for s in M}
  return [(n*z,{s:inv[s]for s in ss}) for ss,n in zip(hits,x['counts'])]
 def variances(rows):
  K=defaultdict(Q)
  for w,cs in rows:
   for x,u in cs.items():
    if not set(x)&set('XY'):continue
    for y,v in cs.items():
     if [i for i,t in enumerate(x)if t in 'XY']!=[i for i,t in enumerate(y)if t in 'XY']:continue
     assert all(i==j or 'I'in (i,j)for i,j in zip(x,y))
     key=sum(1<<k for k,(i,j)in enumerate(zip(x[::-1],y[::-1]))if i!=j)
     K[key]+=w*u*v
  return [sum((-1 if (k&mask).bit_count()&1 else 1)*u for mask,u in K.items())for k in range(64)]
 controls=dict(original44=t['joined'],sat41=q['saturation'],best41_weighted=a['0000'],all46_weighted=g,old44_uniform=dict(bases=a['table_z']['bases'],counts=[1]*44),group41_1111_uniform=dict(bases=a['1111']['bases'],counts=[1]*41))
 V={k:variances(coeffs(v))for k,v in controls.items()}
 if (folder/'states.json').exists():
  d=load(folder/'states.json')['evaluated']
  for k,v in V.items():assert max(abs(float(q)-s)for q,s in zip(v,d[k]['computational_basis'],strict=True))<1e-11
 result={}
 for i,j in [('original44','sat41'),('old44_uniform','group41_1111_uniform'),('best41_weighted','all46_weighted')]:
  change=[p-q for p,q in zip(V[j],V[i])]
  result[j+'_minus_'+i]=dict(strictly_higher=sum(v>0 for v in change),strictly_lower=sum(v<0 for v in change),
   lower_scaled_1e9=[math.floor(10**9*q)for q in change],upper_scaled_1e9=[math.ceil(10**9*q)for q in change])
  print(i,j,result[j+'_minus_'+i]['strictly_higher'],result[j+'_minus_'+i]['strictly_lower'])
 return result
if __name__=='__main__':dump(folder/'product.json',run())
