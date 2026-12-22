from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from lih_cube import *
P=list(permutations(U));all3=list(product(range(1,4),repeat=2))
def create():
 global G,T,covers,nexts,needs,valid,L,M
 L=[[bits(16*b+4*c+d for b,d in enumerate(p))for p in P]for c in U]
 M=[[bits(16*b+4*c+d for b,c in enumerate(p))for p in P]for d in U]
 T=[((b<<4)|(c<<2)|d)for b,c,d in Q]
 quad=[]
 links=[bits(i for i in T if i>j and not noncomm(i,j))for j in T]
 for j in T:
  for i in indices(links[j]):
   for h in indices(links[i]&links[j]):
    for v in indices(links[h]&links[i]&links[j]):
     row=(j,i,h,v)
     mask=0
     for s,(e,f)in enumerate(all3):
      z={int((Q[x][1]in(0,e))^(Q[x][2]in(0,f)))for x in row}
      if len(z)==1:mask|=1<<(2*s+z.pop())
     quad.append((bits(row),mask))
 assert len(quad)==720
 G=quad;valid=(1<<len(G))-1
 covers=[bits(j for j,(p,_)in enumerate(G)if p>>b&1)for b in T]
 needs=[bits(j for j,(_,q)in enumerate(G)if q>>b&1)for b in range(18)]
 nexts={a:valid&~union(covers[t]for t in indices(a))for a,_ in quad}
def union(S):
 v=0
 for q in S:v|=q
 return v
def rowperm(l,m):
 V=list(product(P,repeat=l-1))
 cur=set((P[0],*v)for v in V)
 while cur:
  first=min(cur);yield first
  pp=[t for t in P if set(t[:m])==set(range(m))]
  for v in set(permutations(first)):
   for s in pp:
    x=tuple(tuple(s[p[v[0].index(s.index(b))]]for b in U)for p in v)
    cur.discard(x)
def run(l=3,m=3,stop=True):
 stats=Counter();st=time.monotonic()
 def cover(rem,todo,pool,z):
  if not rem:return []if not todo else None
  stats['depth'+str(z)]+=1
  if todo.bit_count()>3*z:return
  if pool.bit_count()<z:return
  best=999
  # branch on one required binary, de-duplicate any later occurrences
  if todo:
   for i in indices(todo):
    mask=needs[i]&pool
    s=mask.bit_count()
    if not s:return
    if s<best:choice=mask;best=s
  for i in indices(rem):
   mask=covers[i]&pool;s=mask.bit_count()
   if not s:return
   if s<best:choice=mask;best=s
  for j in indices(choice):
   p,q=G[j];pool^=1<<j
   sub=cover(rem^p,todo&~q,pool&nexts[p],z-1)
   if sub is not None:return sub+[p]
 def launch(Y,add,rem,pool):
  if add<m:
   for q in M[add]:
    if q&rem!=q:continue
    sol=launch(Y+[q],add+1,rem^q,pool&nexts[q])
    if sol:return sol
  else:
   stats['LM']+=1
   sol=cover(rem,2**18-1,pool,16-l-m)
   if sol is not None:return Y+sol
 for triple in rowperm(l,m):
  stats['L']+=1
  pp=[L[i][P.index(v)]for i,v in enumerate(triple)]
  rem=(1<<64)-1;pool=valid
  for q in pp:rem^=q;pool&=nexts[q]
  Y=launch(pp,0,rem,pool)
  if Y:
   stats['hit']+=1
   if stop:
    print(l,m,stats,round(time.monotonic()-st,3),flush=True)
    raise AssertionError('A tiling passed all tests.')
 print(l,m,stats,round(time.monotonic()-st,3),flush=True)
 return dict(stats)

def verify():
 # The decisive list consists of 63 cells, 3 C rows, 4 D rows, 9 CD split tests.
 # Test the reduction directly against original Pauli strings.
 selected=[i for i in range(81)if i not in (0,67)]
 def odd(j,k):return sum(a!=b and 'I'not in(a,b)for a,b in zip(labels[j],labels[k]))%2
 assert len(set(labels))==81 and set(labels)<=set(x.original)
 for i,j in combinations(range(81),2):
  assert odd(i,j)==noncomm(i,j)
  if i>=64:continue
  b,c,d=Q[i]
  if j<64:expect=sum(a!=b for a,b in zip(Q[i],Q[j]))%2
  elif j<68:expect=c!=j-64
  elif j<72:expect=d!=j-68
  else:
   e,f=all3[j-72];expect=(c in (0,e))^(d in (0,f))
  assert odd(i,j)==expect
 create()
 four=[tuple(indices(q))for q,_ in G]
 assert len(four)==len(set(four))==720
 assert all(i^j^k^l==0 for i,j,k,l in four)
 assert all(not any(all(not odd(i,u) for i in h)for u in T if u not in h)for h in four)
 triples={t for h in four for t in combinations(h,3)}
 assert len(triples)==4*720
 for i,j,k in combinations(T,3):
  if not (odd(i,j)or odd(j,k)or odd(i,k)):assert (i,j,k)in triples
 # Every split test either accepts a quartet, rejects all of it, or accepts two cells.
 hist=Counter()
 for h in four:
  for j in range(64,81):
   v=sum(odd(i,j)for i in h)
   assert v!=1
   if j>=72:assert v in (0,2,4)
  kind=tuple(len(set(a))for a in zip(*(Q[t]for t in h)))
  hist[kind]+=1
 stats=run(3,4)
 assert stats['LM']==144274 and not stats.get('hit')
 x.upper()
 out=dict(excluded_cube='000',excluded_test='C=3',
          size=len(selected),edges=sum(odd(i,j)for i,j in combinations(selected,2)),
          types={str(k):a for k,a in hist.items()},triples=len(triples),counts=stats,
          words=[dict(id=i,label=labels[i])for i in selected])
 dump(r/'cube/witness79.json',out)
 print('PASS',out['size'],out['edges'],out['types'])
if __name__=='__main__':verify()
