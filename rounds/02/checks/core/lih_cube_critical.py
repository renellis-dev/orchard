from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

from lih_cube import *
from itertools import combinations_with_replacement as combrep
@lru_cache(None)
def typemap(i):
 c,d=divmod(i,4)
 return tuple(1 if (c in (0,a))==(d in (0,b))else -1 for a,b in product(range(1,4),repeat=2))
def exceptional(used):
 E=[set() for n in range(3)]
 for row in maxsets():
  T=[i for i in row if i<64]
  if len(T)==4:continue
  for n in range(3):
   for sub in combinations(T,n):
    if any(x%16==0 for x in sub):continue
    E[n].add((tuple(sorted(u%16 for u in sub)),tuple(i for i in row if i in used)))
 return E
@lru_cache(None)
def axis(a,t,r,delta,need):
 low=high=0
 for x,v in enumerate(delta):
  u=a+t+r+v
  if u%2:return False
  u//=2
  low+=max(int((need>>x)&1),-((t-u)//2))
  high+=u//2
  if max(int((need>>x)&1),-((t-u)//2))>u//2:return False
 return low<=a<=high
def aggregates(used):
 E=exceptional(used)
 for exs in [[()],[(q,)for q in E[0]],[(q,)for q in E[1]],[(q,)for q in E[2]],list(combrep(E[2],2))]:
  out=Counter();sol=set()
  for qs in exs:
   r=len(qs);A=tuple(v for q,g in qs for v in q)
   needed=set(used)-{j for q,g in qs for j in g}
   nc=bits(j-64 for j in needed if j<68);nd=bits(j-68 for j in needed if 68<=j<72)
   cnt=4*(1-r)+len(A);base=(0,0,0,0)+A
   for added in combrep(range(16),cnt):
    out['cases']+=1
    s=[sum(typemap(i)[j]for i in added)-sum(typemap(i)[j]for i in base)for j in range(9)]
    if any(i%4 for i in s):continue
    out['signed']+=1
    need=[2*max(v//4,int(72+j in needed))-v//4 for j,v in enumerate(s)]
    total=sum(need)
    delta=[added.count(i)-base.count(i)for i in range(16)]
    dc=tuple(sum(delta[i*4:i*4+4])for i in range(4))
    dd=tuple(sum(delta[i::4])for i in range(4))
    for l in range(nc.bit_count(),17-r-nd.bit_count()):
     for m in range(nd.bit_count(),17-r-l):
      n=16-r-l-m
      for t in range((3*n-total)//2+1):
       k=n-t
       if k<0 or (3*k+t-total)%2:continue
       if not axis(l,t,r,dc,nc) or not axis(m,t,r,dd,nd):continue
       out['keep']+=1;sol.add((qs,added,k,l,m,t))
  print(len(exs),out,flush=True)

  yield dict(total=out["cases"],integral=out["signed"],survive=sorted(sol))

def swap(i,j):
 a=list(range(4));a[i],a[j]=a[j],a[i];return a
def controls(I):
 from lih_cube_controls import build
 p=r/'cube';sol={key:[[u for u in g if u in I]for g in groups]for key,groups in build().items()}
 for u in sorted(i for i in I if i<64):
  b,c,d=Q[u];c1=(1 if c==2 else c);d1=int(d!=0)
  B,C,D=swap(0,b),swap(c1,c),swap(d1,d)
  def tr(i):
   if i<64:
    a,j,k=Q[i];return 16*B[a]+4*C[j]+D[k]
   if i<68:return 64+C[i-64]
   if i<72:return 68+D[i-68]
   l,n=divmod(i-72,3)
   return 72+3*(C[l+1]-1)+D[n+1]-1
  G=load(p/f'minus-{4*c1+d1}.json')
  sol[str(u)]=[[tr(i)for i in g]for g in G]
 assert {int(k)for k in sol}==I
 pairs=0
 for key,groups in sol.items():
  assert len(groups)==16 and sorted(sum(groups,[]))==sorted(I-{int(key)})
  for g in groups:
   for i,j in combinations(g,2):
    assert sum(a!=b and 'I'not in(a,b)for a,b in zip(labels[i],labels[j]))%2==0
    pairs+=1
 dump(p/'critical76.json',sol)
 return pairs
def critical():
 I=set(range(81))-{0,16,32,48,67}
 assert len(I)==76
 stats=list(aggregates(set(range(64,81))-{67}))
 survivors=sum((item['survive']for item in stats),[])
 assert survivors==[((),(0,)*4,5,3,5,3),((),(0,)*4,6,4,4,2),((),(0,)*4,8,4,4,0),((((),(64,68)),),(),9,3,3,0)]
 assert not axis(9,0,1,(-1,)*4,0)
 assert all(not any(sum(q.count(i)%2 for i in range(4))!=4 and axis(k,t,0,tuple(q.count(i)-1 for i in range(4)),0)
          for q in combrep(range(4),4))for _,_,k,l,m,t in survivors[:3])
 T=load(r/'cube/witness79.json');assert T['counts']['LM']==144274 and T['counts'].get('hit',0)==0
 assert {d['id']:d['label'] for d in T['words'] if d['id'] in I}=={i:labels[i]for i in I}
 assert len(set(labels))==81 and set(labels)<=set(x.original)
 E=sum(noncomm(i,j)for i,j in combinations(I,2))
 pairs=controls(I)
 G=maxsets();z=Counter(sum(i<64 for i in g)for g in G)
 assert z=={4:720,2:432,1:100}
 print('PASS 17-vertex-critical, vertices',len(I),'edges',E,'control pairs',pairs)
 dump(r/'cube/witness76.json',dict(size=len(I),edges=E,pairs=pairs,maximal=z,patterns=stats,
            words=[dict(id=i,label=labels[i])for i in sorted(I)]))
if __name__=='__main__':critical()
