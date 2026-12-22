from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
"""Give a 16-coloring after deleting any of the sixteen tests in the 79-word certificate."""
from lih_cube import *
p=r/'cube'
def build():
 target=set(range(81))-{0,67}
 out={}
 for i in sorted(t for t in target if t>=64):
  C,D=list(U),list(U)
  if i<68:
   groups=load(p/'cover-24.json')
   C=[j for j in range(3)if j!=i-64]+[i-64,3]
  elif i<72:
   groups=load(p/'cover-33.json')
   D=[d for d in U if d!=i-68]+[i-68]
  else:
   groups=[[v for v in row if v<64]for row in load(p/'ok-72.json')]
   a,b=divmod(i-72,3);C[1],C[a+1]=C[a+1],C[1];D[1],D[b+1]=D[b+1],D[1]
  G=[[16*b+4*C[c]+D[d]for b,c,d in map(Q.__getitem__,row)]for row in groups]
  assert len(G)==16 and sorted(sum(G,[]))==list(range(64))
  for v in sorted(t for t in target if t>=64 and t!=i):
   g=next(g for g in G if not any(noncomm(v,j)for j in g));g.append(v)
  out[str(i)]=[[j for j in g if j]for g in G]
 return out
def verify(out):
 chosen={v['id'] for v in load(p/'witness79.json')['words']}
 for key,groups in out.items():
  assert int(key)in chosen
  assert len(groups)==16 and sorted(sum(groups,[]))==sorted(chosen-{int(key)})
  for g in groups:
   assert all(sum(x!=y and 'I'not in(x,y)for x,y in zip(labels[i],labels[j]))%2==0 for i,j in combinations(g,2))
 return len(out)
if __name__=='__main__':
 c=build()
 print('verified controls',verify(c))
 dump(p/'controls.json',c)
