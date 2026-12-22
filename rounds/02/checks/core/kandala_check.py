from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Integer verification for BeH2 without a solver or the generator. Optional --source reads both preprints."""
from itertools import combinations,product
F=r/'kandala'
def checksource(t):
 import pypdf,re
 from decimal import Decimal
 for i,h in enumerate(t['sha256'],1):
  p=m/('uptake/kandala-2017-v%d.pdf'%i);assert sha(p)==h
  doc=pypdf.PdfReader(str(p));text=' '.join(pg.extract_text()for pg in doc.pages[20:23])
  for n in ('2','4','6'):
   z=re.findall(r'\b([IXYZ]{%s})\s+(-?\d+\.\d+)'%n,text)
   assert len(z)==len(set(i for i,v in z))==len(t['items'][n]['coefficients_millionths'])
   assert {s:int(Decimal(x)*10**6)for s,x in z}==t['items'][n]['coefficients_millionths']
def run(t,z):
 # Symplectic local conflict bitmask. Count differing nonidentity coordinates without calling generator.
 def mask(s,letters):return sum(1<<i for i,c in enumerate(s)if c in letters)
 def bits(s):return mask(s,'XY'),mask(s,'YZ')
 def conflicts(x,y):
  a,b=bits(x);c,d=bits(y);return (a&d)^(b&c)
 for n,nterms,ng in [('2',4,2),('4',99,25)]:
  a=t['items'][n]['coefficients_millionths'];full=[x for x in a if 'I'not in x]
  assert len(a)==nterms and len(full)==ng and all(any(not conflicts(x,y) for y in full)for x in a)
 raw=t['items']['6'];terms=sorted(raw['coefficients_millionths'])
 assert len(terms)==164 and all(len(x)==6 and set(x)<=set('IXYZ')for x in terms)
 def verify(g,num,mode):
  assert len(g)==num and all(g) and sorted(sum(g,[]))==terms
  assert not any(conflicts(x,y).bit_count()%mode for row in g for x,y in combinations(row,2))
 verify(raw['joined'],44,7);verify(z['saturation'],41,7);verify(z['static_lf'],42,7);verify(z['fc8'],8,2)
 assert len(z['anticommuting'])==8 and set(z['anticommuting'])<=set(terms)
 assert all(conflicts(x,y).bit_count()%2==1 for x,y in combinations(z['anticommuting'],2))
 B=[''.join(i)for i in product('XYZ',repeat=6)]
 P={b:set(x for x in terms if not conflicts(b,x))for b in B}
 masks={x:frozenset(i for i,b in enumerate(B)if x in P[b])for x in terms}
 # Independently drop every constraint implied by a different term and split remaining incidence graph.
 max_terms={x for x in terms if not any(masks[y]<masks[x] for y in terms)}
 unclaimed=set(max_terms);blocks=[]
 while unclaimed:
  hit={min(unclaimed)}
  while True:
   aux={v for v in unclaimed if any(masks[u]&masks[v]for u in hit)}
   if hit==aux:break
   hit=aux
  unclaimed-=hit;blocks.append(hit)
 blocks.sort(key=lambda v:(len(v),sorted(v)))
 assert Counter(map(len,blocks))=={1:25,2:10,4:1,24:1}
 fixed=[]
 for v in blocks[:-1]:
  cover=[b for b in B if v<=P[b]]
  assert len(cover)==1;fixed.append(cover[0])
 assert sorted(fixed)==z['fixed']
 D=blocks[-1]
 columns={b:frozenset(P[b]&D)for b in B}
 maximal={b:q for b,q in columns.items()if not any(q<h for h in columns.values())}
 assert len(maximal)==16 and len(set(maximal.values()))==16
 rows=sorted(maximal)
 assert not any(set.union(set(),*(maximal[b]for b in Q))==D for Q in combinations(rows,4))
 optimal=[]
 for Q in combinations(rows,5):
  if set.union(set(),*(maximal[b]for b in Q))!=D:continue
  # A non-maximal row could be extended to a maximal row. Check no such shrinkage exists in an optimum.
  for b in Q:
   needed=D-set.union(set(),*(maximal[x]for x in Q if x!=b))
   assert [x for x,v in columns.items() if needed<=v]==[b]
  assert set.union(*(P[b]for b in fixed+list(Q)))==set(terms)
  optimal.append(Q)
 assert len(optimal)==16 and set(optimal)=={tuple(sorted(q))for q in z['free'].values()}
 # Confirm the advertised 49+24 decomposition in the input as well.
 l=['XXX','XXZ','YXY','ZXX','ZXZ','YYI','IYY'];grid={x+y for x in l for y in l}
 assert grid|D==max_terms and len(grid)==49
 pairs=set()
 for i,j in combinations([0,2,3,5],2):
  for x,y in product('XZ',repeat=2):
   s=['I']*6;s[i]=x;s[j]=y;s[1 if i<3 else 4]='Z';s[1 if j<3 else 4]='Z';pairs.add(''.join(s))
 assert pairs==D and len(D)==24
 ck=dict(minimal_constraints=sorted(max_terms),component_sizes=sorted(map(len,blocks)),pair_grid=sorted(D),
       bases_checked=len(B),binary_rows=rows,four_row_subsets=math.comb(16,4),five_row_subsets=math.comb(16,5),optimal_templates=len(optimal),
       local_conflict_edges=sum(bool(conflicts(x,y))for x,y in combinations(terms,2)),fc_conflict_edges=sum(conflicts(x,y).bit_count()%2 for x,y in combinations(terms,2)),
       QWC=41,FC=8)
 print({k:v for k,v in ck.items() if type(v)==int})
 return ck
if __name__=='__main__':
 t=load(F/'terms.json')
 if '--source' in sys.argv:checksource(t);print('v1 and v2 parsed via pypdf')
 out=run(t,load(F/'sets.json'));dump(F/'checked.json',out)
