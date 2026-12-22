from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from itertools import combinations,product
from functools import reduce
import operator
raw=ROOT/'cases/lih/lih_jw.json'
original=load(raw);words=list(original)
assert len(words)==630 and sha(raw)=='86da70308552850a56045fdae64003b3760980d8b365056306802e18f9999d6f'
def pack(word):
 return sum((int(s in 'XY')|(int(s in 'ZY')<<12))<<i for i,s in enumerate(word))
def parity(u,v):
 return (((u>>12)&v)^((v>>12)&u)).bit_count()%2
def gen(t):
 i=t//2
 return 1<<i|(((1<<(i+t%2))-1)<<12)
def prod(ts):return reduce(operator.xor,map(gen,ts),0)
known={pack(s):s for s in words}
by_gen={prod(ts):ts for k in [2,4] for ts in combinations(range(24),k)}
assert set(known)<=set(by_gen)
def collection(ordset,special,p=(0,1,2,3)):
 def singles(a,b):
  return {prod([4*(u if k==a else v if k==b else special[k])+k for k in range(4)]) for u,v in product(ordset,repeat=2)}
 def doubles(a,b):
  return {prod([4*k+a for k in i]+[4*k+b for k in j]) for i,j in product(combinations(ordset,2),repeat=2)}
 return [{prod([4*u+k for k,u in enumerate(row)]) for row in product(ordset,repeat=4)}]+[singles(a,b) for a,b in combinations(range(4),2)]+[doubles(*p[:2]),doubles(*p[2:])]
# Work with supports only. No coefficients converted into measurement costs.
from itertools import permutations
core=(0,1,2,5)
def upper():
 g=[line.split() for line in read(ROOT/'cases/lih/group17.txt').splitlines() if line.strip()]
 assert len(g)==17 and sorted(sum(g,[]))==sorted(words)
 for row in g:assert not any(parity(pack(x),pack(y)) for x,y in combinations(row,2))
 return [len(grp) for grp in g]
def taper():
 # Select canonical representatives modulo the two spin-parity Z symmetries.
 ev=sum(1<<i for i in range(0,12,2))<<12;od=ev<<1
 assert all(not parity(u,s) for s in [ev,od]for u in known)
 reduced={}
 for u in known:
  v=u
  for pivot,g in [(10,ev),(11,od)]:
   if v&(1<<(12+pivot)):v^=g
  assert v>>(12+10)==0
  reduced[u]=v&~(3<<10)
 assert len(set(reduced.values()))==630 and 0 not in reduced.values()
 assert all(parity(u,v)==parity(reduced[u],reduced[v]) for u,v in combinations(known,2))
 return dict(vertices=len(known),edges=sum(parity(u,v)for u,v in combinations(known,2)),pairs=math.comb(len(known),2),masks=[ev,od])
def choose(T):
 N=set(T)
 for v in T:
  if v in N:
   comp=prod([4*u+k for u in core for k in set(t%4 for t in by_gen[v])])^v
   assert comp in T and comp!=v and comp in N
   yield min((v,comp),key=lambda v:known[v]),max((v,comp),key=lambda v:known[v])
   N.remove(v);N.remove(comp)
def witness():
 subsets=[]
 for base in combinations(range(6),4):
  other=set(range(6))-set(base)
  if not collection(base,[0]*4)[0]<=known.keys():continue
  for special in product(other,repeat=4):
   for k in (1,2,3):
    perm=(0,k,*sorted({1,2,3}-{k}))
    blocks=collection(base,special,perm)
    if set.union(*blocks)<=known.keys():subsets.append((base,special,perm))
 print('424 copies in common-base family',subsets)
 U,ab,ac,ad,bc,bd,cd,D,E=collection(core,[3]*4)
 assert len(set.union(U,ab,ac,ad,bc,bd,cd,D,E))==424
 compressed=dict()
 compressed['core']=sorted(known[k]for k in U)
 for key,L in [('AC',ac),('AD',ad)]:
  compressed[key]=sorted(known[k] for k in L if 0 in by_gen[k])
  assert len(compressed[key])==4
 for key,L in [('AB',D),('CD',E)]:
  for v,w2 in choose(L):assert all(parity(v,x)==parity(w2,x)for x in U)
  compressed[key]=sorted(known[k]for k,h in choose(L))
 assert len(set(sum(compressed.values(),[])))==300
 dump(r/'lih/witness300.json',compressed)
 return dict(copies=subsets,count_300={k:len(v) for k,v in compressed.items()},unused=len(known)-300)
def weight_check():
 # Check how many removed core words would be needed for exceptions on a projection.
 grid=list(product(range(4),repeat=2))
 examples={'P':[(i,i)for i in range(4)]*4, 'U':grid,'H':[(i,j) for i,j in grid if i//2==j//2]*2}
 summary={}
 for key,points in examples.items():
  defects={g:frozenset(k for k,(a,b)in enumerate(points)if (a==g[0])!=(b==g[1]))for g in grid}
  good=[d for d in defects.values()if d]
  summary[key]=dict(histogram=dict(Counter(len(D)for D in defects.values())),removals_for_three_extra_cells=min(len(set().union(*pick))for pick in combinations(good,3)),min_violations_for_pair=min(z for a,b in product(combinations(range(4),2),repeat=2)if (z:=sum((i in a)!=(j in b) for i,j in points))>0))
 print(summary)
 return summary
if __name__=='__main__':
 report=dict(input_sha=sha(raw),upper=upper(),quotient=taper(),witness=witness(),projection=weight_check())
 print(report['quotient']);dump(r/'lih/structure.json',report)
