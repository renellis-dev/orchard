from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Read-only certificate proof for N097. Python standard library. Does not import solver or generator."""
from itertools import permutations
from functools import lru_cache
folder=r/'discovery'
X=load(folder/'N097.json')['jobs'];T=load(folder/'N097-interval.json')['source']
C='BGFACED';E='BGFAECD';orders=[''.join(x)for x in permutations('ABCDEFG')]
def direct(p,M):
 t=[0]*7
 for k in range(24):
  for i,j in enumerate(p): t[i]=max(t[i-1]if i else 0,t[i])+M[j][k]
 return t[-1]
def validate(x,sc,err,zero):
 assert set(x)==set(X)
 for j,row in x.items():
  assert len(row)==24 and all(type(v)==int and v>=0 for v in row)
  for v,y in zip(row,X[j]):assert abs(v-sc*y)<=err and (not zero or y!=0 or v==0)
  for k in range(1,24):
   assert abs(sum(row[:k])-sc*T[j][2*k-2])<=err
   assert abs(sum(row[-k:])-sc*T[j][2*k-1])<=err
def graph(j,zero):
 edges=[]
 def arc(i,k,n):
  v=0 if zero and n==0 else 1
  edges.extend([(i,k,2*n+v),(k,i,-max(2*n-v,0))])
 for i,y in enumerate(X[j]):arc(i,i+1,y)
 for k in range(1,24):arc(0,k,T[j][2*k-2]);arc(24-k,24,T[j][2*k-1])
 allpairs=[]
 for start in range(25):
  D=[2**40]*25;D[start]=0
  for _ in range(24):
   for i,k,v in edges:D[k]=min(D[k],D[i]+v)
  assert D[start]==0 and all(D[k]<=D[i]+v for i,k,v in edges)
  allpairs.append(D)
 return allpairs
def verify(zero):
 state=load(folder/'N097-regret.json')['results'][str(zero)]
 G={j:graph(j,zero)for j in X}
 # Independently build a universal lower bound for every order by row suffixes.
 @lru_cache(None)
 def lower(q):
  if not q:return (-10**9,)*23+(0,)
  D=G[q[0]];after=lower(q[1:])
  return tuple(max(after[k]-D[k+1][u] for k in range(u,24))for u in range(24))
 lb={q:lower(q)[0] for q in orders}
 # Upper bound for the duration of every candidate path completing after machine u.
 @lru_cache(None)
 def finish(i,u):
  d=G[C[i]][u]
  return d[24] if i==6 else max(d[k+1]+finish(i+1,k)for k in range(u,24))
 ub=finish(0,0);assert ub==state['upper_candidate']
 @lru_cache(None)
 def sky(q):
  if not q:return (-10**9,)*23+(0,)
  g=G[q[0]];tail=sky(q[1:])
  return tuple(max(tail[k]+g[u][k+1]for k in range(u,24))for u in range(24))
 highs=sorted((sky(q)[0],q)for q in orders)
 assert highs[0]==(ub,C)and highs[1][0]>ub
 refs=['GFABCED','GFACBED','GFACEBD','GFBCAED','GFCABED','GFCBAED']
 fixedpath=[-G['G'][10][0]-G['D'][24][9]-sum(G[a][10][9]for a in p[1:-1])for p in refs]
 assert all(direct(q,X)==815 for q in refs)
 assert all(lb[q]>=h>=1620 for q,h in zip(refs,fixedpath))and min(fixedpath)-ub>=21
 if not zero:assert highs[1][0]==1601 and min(fixedpath)==1620 and ub==1599
 relevant={q for q in orders if q!=C and lb[q]<ub}
 assert relevant==set(state['trial_bounds'])
 counts={}
 for q in sorted(relevant):
  info=state['trial_bounds'][q];Q=info['lower_ref_path'];t=0
  for j in q:
   l,h=Q[j]
   assert l==t and l<h<=24
   t=h-1
  assert t==23 and info['upper_diff']>=-10**6
  # Enumerate the only candidate paths that could beat zero according to the crude bound.
  n=[0]
  def check_paths(i,u,elapsed,delta):
   if elapsed+finish(i,u)<=lb[q]:return -10**9
   j=C[i];d=G[j];l,h=Q[j]
   ans=-10**9
   for b in ([24] if i==6 else range(u+1,25)):
    if i==6 and elapsed+d[u][b]<=lb[q]:continue
    val=delta+min(d[u][b]+d[h][l],d[u][l]+d[h][b])
    if i==6:
     n[0]+=1;ans=max(ans,val)
    else:ans=max(ans,check_paths(i+1,b-1,elapsed+d[u][b],val))
   return ans
  gap=check_paths(0,0,0,0)
  assert gap<=info['upper_diff']
  counts[q]=n[0]
 worst=max(t['upper_diff']for t in state['trial_bounds'].values())
 scenarios=[state['uncertainty_examples'][j]['example']for j in (C,E)]
 for x in scenarios:validate(x,2,1,zero)
 values=[[direct(q,x)for q in orders]for x in scenarios]
 opt=[min(v)for v in values];ranks=sorted((max(values[i][j]-opt[i] for i in (0,1)),q)for j,q in enumerate(orders))
 assert ranks[0]==(worst,C) and ranks[1][0]>worst
 res=dict(horizon=ub,second_horizon=highs[1][0],reference_floor=min(fixedpath),trials=len(relevant),full_paths_visited=counts,regret=worst,all_others_at_least=ranks[1][0],two_adversaries=[[direct(C,x),direct(E,x),opt[i]]for i,x in enumerate(scenarios)])
 print(zero,res)
 return res
def verify_augmented(dat):
 y=dat['times'];validate(y,100,49,True)
 A=[3967,4031,3011,2300,2311,10736,11010];B=[2376,2126,2090,1127,1395,5663,7643];S=[-15916,-19051,-9209,-11732,-9156,-50733,-33674]
 for j,a,b,s in zip('ABCDEFG',A,B,S):
  w=sum((k+1)*v for k,v in enumerate(y[j]));u=25*sum(y[j])-w
  assert abs(u-a*100)<=49 and abs(w-b*100)<=49 and abs(w-u-s*10)<=4
 assert all(direct(q,y)==81333 for q in ['GFABCED','GFACBED','GFACEBD','GFBCAED','GFCABED','GFCBAED'])
 assert direct('GAFCBED',y)==84520 and direct('ABCDEFG',y)==102600 and abs(direct('ECDABGF',y)-85700)<=49
 top=sorted((direct(q,y),q)for q in orders)
 assert top[0][0]<top[1][0]
 return top[:2]
if __name__=='__main__':
 out={str(z):verify(z)for z in (False,True)}
 cases=load(folder/'N097-four.json')['examples']
 x=out['four_tables']={j:verify_augmented(a)for j,a in cases.items()}
 assert x[C][0][1]==E and x[E][0][1]==C
 print(x)
 dump(folder/'N097-regret-check.json',out)
