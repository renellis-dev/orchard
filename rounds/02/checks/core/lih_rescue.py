from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""List all relaxed test gains in one damaged affine tile. No use of inter-test incompatibility."""
from lih_ab_fill import cells,build,grid
from itertools import combinations,product
rows=list(combinations(range(4),2))
doubles=[sum(1<<j for j in range(256)if ((j>>s&3)in a)==((j>>(s+2)&3)in b))for s in (0,4)for a,b in product(rows,repeat=2)]
def score(T):
 cells0=[[a for a in v]for v in [cells[16*i:16*(i+1)]for i in range(6)]]
 z=tuple(sum((T & ~v)==0 for v in a)for a in cells0)
 return z[1],z[4],z[2],z[3],sum((T&~v)==0 for v in doubles[:36]),sum((T&~v)==0 for v in doubles[36:])
def gains():
 S=[grid[i][0]for i in range(3)]+[build()[1][0][0]]
 out={}
 for label,T in zip(['K','L','M','H'],S):
  base=score(T);hit=defaultdict(Counter)
  points=[1<<i for i in range(256)if T>>i&1]
  for lost in range(16):
   for removed in combinations(points,lost):
    s=score(T-sum(removed))
    assert all(q>=p for q,p in zip(s,base))
    inc=tuple(q-p for q,p in zip(s,base))
    hit[lost][inc]+=1
  rec=[]
  for j,z in hit.items():
   top=[(g,n)for g,n in z.items()if not any(all(i<=k for i,k in zip(g,u))and g!=u for u in z)]
   rec.append(dict(lost=j,num=sum(z.values()),maxima=top))
  out[label]=rec
 return out
if __name__=='__main__':
 d=gains();dump(r/'lih/rescue.json',d)
 for k,z in d.items():
  for a in (4,7,8,9,10,11,12):print(k,a,[q for q,n in z[a]['maxima']])
