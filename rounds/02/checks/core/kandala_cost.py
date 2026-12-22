from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Rational comparison of 41 settings to feasible alternatives. Includes coefficient rounding."""
from fractions import Fraction as Q
from itertools import combinations,product
import math
folder=r/'kandala'
def run():
 t=load(folder/'terms.json')['items']['6'];d=load(folder/'designs.json');z=load(folder/'sets.json');a=t['coefficients_millionths']
 data=list(a);c0=[abs(v)*2 for v in a.values()]
 def read_basis(g):
  bases=[]
  for col in zip(*g,strict=True):
   y=set(col)-{'I'};assert len(y)<=1
   bases.append(min(y or {'Z'}))
  return ''.join(bases)
 original=[read_basis(g)for g in t['joined']]
 def use(e,p):return all(x==y or x=='I' for x,y in zip(p,e,strict=True))
 allx=[''.join(p)for p in product('XYZ',repeat=6)]
 providers={b:[j for j,t in enumerate(data)if use(b,t)]for b in allx}
 def cost(cs,N,counts):
  return sum(Q(x*x*N,4*10**12*q)for x,q in zip(cs,counts))
 def rd(x,side=0):return int(x*10**12)if side<0 else math.ceil(x*10**12)
 def check(p,key):
  w=p['counts'];N=sum(w);B=p['bases'];u=p['multipliers_e10']
  assert len(w)==len(set(B))==len(B) and set(B)<=set(allx)
  assert all(type(q)==int and q>=0 for q in w+u)and len(u)==164
  rows=[providers[b]for b in B]
  count=[sum(n for n,L in zip(w,rows)if j in L)for j in range(164)]
  multi=[sum(j in L for L in rows)for j in range(164)]
  F=cost(c0,N,count);U=cost([v+1 for v in c0],N,count)
  def LB(cs):
   return Q(sum(t*z for t,z in zip(cs,u)),10**16)-Q(max(sum(u[i]**2 for i in h)for h in rows),10**20)
  L=LB(c0);l=LB([v-1 for v in c0])
  assert L<=F and l<=U
  if key not in ('table_z_100k','plus_100k'): assert F-L<Q(1,100000)
  return dict(lower=rd(L,-1),upper=rd(F),uniform=rd(cost(c0,len(B),multi)),round_low=rd(l,-1),round_high=rd(U),assign_uniform=rd(Q(len(B)*sum(x*x for x in c0),4*10**12)),min_count=min(w))
 rec={}
 for key,v in z['free'].items():
  assert d[key]['bases']==z['fixed']+v
  rec[key]=check(d[key],key)
 for k in ['plus','table_z','plus_100k','table_z_100k']:
  assert d[k]['bases']==(original if k.startswith('table')else d['0000']['bases']+['XZXXZX'])
  assert sum(d[k]['counts'])==(100000 if k.endswith('100k')else 10**10)
  rec[k]=check(d[k],k)
 best=min(z['free'],key=lambda k:rec[k]['upper'])
 assert best=='0000'and rec[best]['upper']<min(rec[k]['lower']for k in z['free']if k!=best)
 assert min(rec[k]['round_low']for k in z['free'])>max(rec[k]['round_high']for k in ['plus','table_z','plus_100k','table_z_100k'])
 assert min(rec[k]['uniform']for k in z['free'])>rec['table_z']['uniform']+2
 report=dict(scale=10**12,original_44_completed=original,best_41=best,best_uniform=min(z['free'],key=lambda k:rec[k]['uniform']),costs=rec)
 print(best,report['best_uniform'])
 for k in (best,report['best_uniform'],'plus','table_z','plus_100k','table_z_100k'):print(k,*[round(v/10**12,9)for j,v in rec[k].items() if j!='min_count'],rec[k]['min_count'])
 return report
if __name__=='__main__':dump(folder/'comparison.json',run())
