from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Validate the best lower bounds using integer site IDs in the public tables."""
from yrd_centercheck import verify,T,solution,calc,load,dump,folder,ids
from yrd_verify import verify_distance
def check():
 ub,X=solution(50,10)
 rows={}
 for k in (1,10,100):
  z=load(T/f'best-{k}.json')
  assert z['level']==k and len(z['plans'])==2
  x,y=map(set,z['plans']);d=len(x^y)
  assert z['plans']==[sorted(x),sorted(y)]and d==z['distance']
  sc=[calc(v,10)[0]for v in (x,y)]
  assert all(10000*j<=ub*(10000+k)for j in sc)
  up=verify_distance(10,10,k)
  if k==1:
   cc=verify(T/'center-tree-1-joint44500.json')
   assert cc['level']==k
   up=min(up,cc['upper'])
  assert d<=up
  rows[k]=dict(lower=d,upper=up,score=sc,excess_percent=[100*(v-ub)/ub for v in sc],
    count=[len(x),len(y)],only=[len(x-y),len(y-x)],from_optimum=[len(x^X),len(y^X)])
  print(k,rows[k],flush=True)
 return rows
if __name__=='__main__':dump(T/'verified.json',check())
