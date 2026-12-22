from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
"""Exact multicoloring and dual certificates. Uses only integer counts and the standard library."""
from lih_cube import *
def check(groups,I,b):
 counted=Counter()
 pairs=0
 for g in groups:
  assert len(g)==len(set(g))
  counted.update(g)
  for u,v in combinations(g,2):
   assert sum(a!=c and a!='I'and c!='I'for a,c in zip(u,v))%2==0
   pairs+=1
 assert counted==Counter({i:b for i in I})
 return pairs
def full():
 src=load(r/'lih/upper16.json')
 initial=[[x.pack(s)for s in g]for g in src['groups']]
 binary=[u for u,z in x.by_gen.items()if u in x.known and len(z)==4 and
     {k%4 for k in z}in ({0,1},{2,3})and all(k//4 in x.core for k in z)]
 assert len(binary)==72
 expanded=[set(g)|{t for t in binary if all(not x.parity(t,x0)for x0 in g)}for g in initial]
 hist=Counter(sum(t in g for g in expanded)for t in x.known)
 info={}
 for b,twists in ((2,[(1,2,5),(2,1,5)]),(3,[(1,2,5),(2,5,1),(5,1,2)])):
  used=Counter();out=[]
  for Y in twists:
   by=dict(zip((1,2,5),Y))
   def rot(t):return x.prod([4*by[j//4]+j%4 if j%4 in (1,3) and j//4 in by else j for j in x.by_gen[t]])
   assert {rot(t)for t in x.known}==set(x.known)
   for row in expanded:
    G=sorted(x.known[rot(t)]for t in row)
    take=[u for u in G if used[u]<b]
    used.update(take);out.append(take)
  assert len(out)==16*b
  info[b]=dict(length=len(out),pairs=check(out,x.original,b))
  if b==2:
   from fractions import Fraction
   patterns={tuple(i for i,g in enumerate(map(set,out)) if z in g)for z in x.original}
   assert len(patterns)==131 and all(len(q)==2 for q in patterns)
   L=Fraction(2103,1000)
   assert sum(L**i/math.factorial(i)for i in range(12))>Fraction(131,16)
   assert Fraction(17,16)**86>1+L*86 and (1+86*L)/16>L
   info[b].update(patterns=131,asymptotic_threshold=86)
  dump(r/f'lih/fold-{b}.json',out)
 # The 256 core items form an induced graph with independence number 16.
 # A direct matrix bound: any compatible set translates to a totally singular binary subspace
 # in rank 8 on which the polar form vanishes. Check the entire induced graph.
 G={x.prod([4*x.core[j]+i for i,j in enumerate(q)])for q in product(U,repeat=4)}
 assert len(G)==256 and G<=set(x.known)
 C={row:x.prod([4*x.core[j]+i for i,j in enumerate(row)])for row in product(U,repeat=4)}
 assert all(sum(u!=v for u,v in zip(row,col))%2==x.parity(C[row],C[col]) for row,col in combinations(C,2))
 return dict(before=hist,after=info)
def small():
 p=r/'cube'
 I=sorted(set(range(81))-{0,16,32,48,67})
 W=load(p/'dual.json')
 wgt={int(i):v for i,v in W['weights'].items()}
 assert sorted(wgt)==I and min(wgt.values())>0
 assert W['scale']==24 and sum(wgt.values())==376
 # Independent enumeration of ALL independent sets using raw Pauli strings of the 76 vertices,
 # without the maximal-set helper and without checking only preselected types.
 ok={}
 for i in I:
  ok[i]=bits(j for j in I if j>i and sum(a!=b and 'I'not in(a,b)for a,b in zip(labels[i],labels[j]))%2==0)
 sizes=Counter()
 def dfs(available,count,weight):
  assert weight<=24
  sizes[count]+=1
  for i in indices(available):dfs(available&ok[i],count+1,weight+wgt[i])
 dfs(bits(I),0,0)
 info={}
 for b in [2,3,4]:
  v=load(p/f'fold-{b}.json');need=(47*b+2)//3
  assert len(v)==need
  pairs=check([[labels[j]for j in g]for g in v],[labels[i]for i in I],b)
  info[b]=dict(length=len(v),pairs=pairs)
 return dict(sets=sizes,checked=sum(sizes.values()),folds=info)
if __name__=='__main__':
 v=dict(full=full(),small=small())
 print(v);dump(r/'cube/folds-checked.json',v)
