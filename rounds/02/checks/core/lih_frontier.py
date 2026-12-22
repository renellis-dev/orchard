from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Numerical checks behind the 265-term obstruction and the 16-deletion theorem."""
from lih_structure import pack,original,by_gen,core,parity,known,upper
from itertools import combinations,product
def classify():
 rows=load(r/'lih/product-relaxation.json')
 exact=load(r/'lih/mixed.json')
 totals={}
 for k in ['6','8']:
  assert rows['loss'][k]==exact['hist'][k] and rows['directions'][k]==exact['directions'][k]
  outcomes=[tuple(map(int,t.split('_')))for t in exact['directions'][k]]
  totals[k]=dict(max_one=max(map(max,outcomes)),max_both=max(map(sum,outcomes)),solutions=sum(exact['hist'][k].values()))
  assert totals[k]['max_one']<9 and totals[k]['max_both']==14
 # a 2+2 split on each side, plus an orientation
 M=[]
 for a,b,t in product(range(1,4),range(1,4),range(2)):
  M.append((a,b,t,{(x,y)for x,y in product(range(4),repeat=2)if ((x in (0,a))^(y in (0,b)))==t}))
 n=0
 for q in itertools.combinations_with_replacement(range(len(M)),4):
  if all(sum((x,y) in M[z][-1] for z in q)==2 for x,y in product(range(4),repeat=2)):
   counts=Counter(M[z][:2]for z in q)
   assert all(t%2==0 for t in counts.values());n+=1
 assert load(r/'lih/projection.json')['success']==144
 def options(demand):
  return [(k,l,h,t)for k,l,h,t in product(range(17),repeat=4) if k+l+h+t==16 and min(l,h)>=4 and
    6*k+2*t>=demand and all((q+t)%2==0 for q in [k,l,h])and (t or k%4==0)and t!=1]
 assert options(36)==[(6,4,4,2),(8,4,4,0)] and options(32)==[(4,4,4,4)]+options(36)
 return dict(types36=options(36),types32=options(32),counts=totals,balanced_H=n)
def proof():
 sets=load(r/'lih/blocks.json')
 assert all(v[1]==0 for v in original.values())
 coeff=sorted((abs(v[0]),s)for s,v in original.items())
 holes=[s for a,s in coeff[:8]]
 assert len(set(a for a,s in coeff[:8]))==1 and coeff[8][0]>coeff[7][0] and set(holes)<=set(sets['core'])
 def decode(s):return tuple(core.index(j//4) for j in sorted(by_gen[pack(s)],key=lambda j:j%4))
 vectors=[decode(u)for u in holes]
 X=[sum(x<<(2*j) for j,x in enumerate(v))for v in vectors]
 span={0}
 for v in X:span|={x^v^X[0]for x in span}
 assert len(span)==32
 def compatible(I):return all(sum(x!=y for x,y in zip(vectors[a],vectors[b]))%2==0 for a,b in combinations(I,2))
 assert not any(compatible(q)for q in combinations(range(8),5))
 details=[]
 for I in combinations(range(8),4):
  if compatible(I):
   freq=[sorted(Counter((vectors[t][a],vectors[t][b])for t in I).values()) for a,b in [(0,2),(1,3),(0,3),(1,2)]]
   assert [2,2]not in freq
   details.append([I,freq])
 assert len(details)==4
 basic=load(r/'lih/witness281.json')
 # Verify all single and AB incidence requirements from the raw Jordan-Wigner indices.
 slim=dict(core=sorted(set(basic['core'])-set(holes)),AC=basic['AC'],AD=basic['AD'],AB=basic['AB'])
 assert {decode(t) for t in basic['core']}==set(product(range(4),repeat=4))
 for k,d in [('AC',2),('AD',3)]:
  assert {frozenset(by_gen[pack(t)])for t in slim[k]}=={frozenset([0,4*u+d]+[12+a for a in range(1,4)if a!=d])for u in core}
 assert {frozenset(by_gen[pack(t)])for t in slim['AB']}=={frozenset((0,4*a,1,4*b+1))for a,b in product(core[1:],repeat=2)}
 assert len(set(sum(slim.values(),[])))==265
 dump(r/'lih/witness265.json',slim)
 upper()
 g=load(r/'lih/upper16.json');discarded=g['excluded']
 assert sorted(sum(g['groups'],[])+discarded)==sorted(original)and len(g['groups'])==len(discarded)==16
 assert set(discarded)<=set(sets['pairs'])
 pars=0
 for group in g['groups']:
  assert len(set(group)&set(sets['core']))==16
  for a,b in combinations(group,2):
   assert sum(x!=y and 'I'not in(x,y)for x,y in zip(a,b))%2==0
   pars+=1
 return dict(holes=holes,vectors=vectors,rank=5,cliques=details,least=coeff[0][0],next=coeff[8][0],restricted_size=265,cutoff_example=0.00004,terms_retained=sum(a>=0.00004 for a,s in coeff),upper16_pairs=pars,**classify())
if __name__=='__main__':
 d=proof();dump(r/'lih/frontier.json',d)
 print({k:v for k,v in d.items()if k not in ('holes','vectors','cliques')})
