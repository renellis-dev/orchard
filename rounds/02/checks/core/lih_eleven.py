from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Independent reconstruction of the finite steps of the 11-deletion lower bound.
Start with all 4-dimensional pairwise compatible binary subspaces, indexed in ABCD
order, not the DCBA order or the product/H constructors of the other enumerator.
"""
from itertools import product,combinations,permutations,combinations_with_replacement
from functools import lru_cache
from math import prod
dir0=r/'lih'
U=range(4);C=list(product(U,repeat=4));P=list(permutations(U));V=list(combinations(U,2))
# Record each two-subset of A (or C) up to complement, and a signed full choice for B (or D).
eq=[{(a,b)for a,b in product(U,repeat=2)if ((a in i)==(b in j))}for i,j in product(V[:3],V)]
pat=[set(enumerate(v))for v in P]+eq
images=[frozenset(i for i,z in enumerate(eq)if d<=z)for d in pat]
assert [len(z)for z in images]==[3]*24+[1]*18
def bits(xs):return sum(1<<x for x in xs)
def each(z):
 while z:
  v=z&-z;z^=v;yield v.bit_length()-1
def planes():
 legal={i for i,x in enumerate(C)if sum(c!=0 for c in x)%2==0}
 S={frozenset([0])}
 for i in range(4):
  larger=set()
  for line in S:
   for p in legal-line:
    side=frozenset(p^a for a in line)
    if p==min(side)and side<=legal:larger.add(line|side)
  S=larger
  print('dim',i+1,len(S))
 assert len(S)==270
 raw=[]
 for sub in S:
  open0=set(range(256))
  while open0:
   t=min(open0);a={t^c for c in sub};open0-=a
   raw.append(a)
 assert len(raw)==4320
 D=defaultdict(list);extra=[set(),set()];types=Counter()
 for L in raw:
  k=[{(C[i][j],C[i][h])for i in L} for j,h in combinations(U,2)]
  typ=tuple(map(len,k));types[typ]+=1
  for s in k:assert s in pat or len(s)==16
  if len(k[0])in (4,8):
   D[pat.index(k[0]),pat.index(k[5])].append(bits(L))
  elif len(k[1])==4:extra[0].add(bits(L))
  else:extra[1].add(bits(L))
 assert sorted(types.values())==[576,576,576,2592]and list(map(len,extra))==[576]*2
 assert Counter(map(len,D.values()))=={1:576,8:324}
 return D,sorted(set.union(*extra))

def catalog(k,t,limit8=8,gap=1):
 # Instead of exploring an H-prefix tree, fix the first P to the identity, and
 # fill in missing signed images last. Numbers 24..41 denote an H projection.
 q=set();demands=set(range(18))
 pos=[tuple(sorted(4*x+y for x,y in m))for m in pat]
 def save(P0,R):
  cnt=[0]*16
  for j in P0:
   for a in pos[j]:cnt[a]+=4
  for j in R:
   for a in pos[j+24]:cnt[a]+=2
  if sum(max(0,v-k-t)for v in cnt)<=limit8:q.add((P0,tuple(sorted(R))))
 def complete(A,need):
  if len(need)>3*(k-len(A))+t+gap:return
  if len(A)<k:
   for j in range(A[-1],24):complete(A+(j,),need-images[j])
   return
  for m in range(max(0,len(need)-gap),min(len(need),t)+1):
   for picks in combinations(need,m):
    for tail in combinations_with_replacement(range(18),t-m):
     save(A,picks+tail)
 if k:complete((0,),demands-images[0])
 return q
def verify_profiles(k,t,ex):
 projected=set()
 for row in ex:
  v=row['P']+[j+24 for j in row['H']]
  assert len(row['P'])==k and len(row['H'])==t
  assert 2*(18-len(set().union(*(images[j]for j in v))))==row['missing']
  # Force each of its matchings in turn to act as the identity.
  for q in set(row['P']):
   for A in P:
    B=tuple(A[P[q].index(i)]for i in U)
    z=[pat.index({(A[i],B[h])for i,h in pat[t0]})for t0 in v]
    projected.add((tuple(sorted(z[:k])),tuple(sorted(a-24 for a in z[k:]))))
 direct=catalog(k,t)
 assert projected==direct,(k,t,len(projected),len(direct))
 return len(direct)
def patterns():
 assert not catalog(7,0)and not catalog(6,0)
 fixed=catalog(5,3,0,2)
 assert fixed and all(len(set().union(*(images[j]for j in p),h))==18 for p,h in fixed)
 print('tiling: 5+3, normalized',len(fixed))
 alln={}
 for k,t in [(5,3),(6,0),(7,0),(6,1),(7,1),(6,2),(8,0),(5,4),(6,3),(7,2)]:
  key=str(k)+str(t);q=load(dir0/('proj2-'+key+'.json'))
  alln[key]=verify_profiles(k,t,q)
  print(key,alln[key])
 return dict(tiling5=len(fixed),profiles=alln)

# In the 8-fold overlap case, the difference polynomial forces repeated points
# to be mutually compatible. This implementation does NOT need their affine dimension.
compat=[bits(j for j,q in enumerate(C)if sum(i!=h for i,h in zip(p,q))%2==0)for p in C]
@lru_cache(None)
def repeat_ok(A):
 return all(not (A&~compat[j])for j in each(A))
def patterns_for_tests():
 checks=[]
 for a,b in combinations(U,2):
  for i,j in product(U,repeat=2):
   z=bits(v for v,q in enumerate(C)if (q[a]==i)^(q[b]==j))
   checks.append((z,5 if (a,b)in [(0,1),(2,3)]else 2))
 return checks
checks=patterns_for_tests()
def relax2(tiles,Y,paid):
 assert Y.bit_count()==8
 cons=[]
 for clause,cost in checks:
  bad={t&clause&~Y for t in tiles}
  if 0 in bad:continue
  cons.append((sorted(bad,key=int.bit_count),cost))
 # Branch either on two single-test erasures or on a union of unique core erasures.
 def possible(paid,R,delset):
  if paid+delset.bit_count()>3:return False
  if not R:return True
  masks,pen=R[0]
  if possible(paid+pen,R[1:],delset):return True
  for bad in masks:
   if bad.bit_count()>3-paid:break
   if possible(paid,R[1:],bad|delset):return True
  return False
 assert not possible(paid,cons,0)
 return len(cons)
def tryset(PY,Y,b,extras,alltests):
 done=0
 def add(tiles,A,R,V):
  nonlocal done
  count=16-len(tiles)
  if count==0:
   alltests[relax2(tiles,R,b)]+=1
   return
  gap=8-R.bit_count()
  ok=[t for t in V if not (R&t) and (A&t).bit_count()<=gap and repeat_ok(R|(A&t))]
  if len(ok)<count or sum(sorted((v&A).bit_count()for v in ok)[:count])>gap:return
  if count==16-len(PY):done+=1
  for j in range(len(ok)-count+1):add(tiles+[ok[j]],A|ok[j],R|(A&ok[j]),ok[j+1:])
 A0=0
 for q in PY:A0|=q
 add(PY,A0,Y,extras)
 return done
def verify_packing(items,blocks,extras):
 n=0;left=0;hits=Counter()
 for i,l in enumerate(items):
  v=l['P']+[w+24 for w in l['H']]
  for j,y in enumerate(items):
   if l['missing']+y['missing']>2 or i>j:continue
   R=y['P']+[w+24 for w in y['H']]
   count=l['missing']+y['missing']
   def go(inside,Y,avail,tiles):
    nonlocal n,left
    if not avail:
     if len(v)==8 and v[5]>=24:
      assert Y # k=5,t=3 admits no disjoint prefix even with both sides complete.
     n+=1;left+=tryset(tiles,Y,count,extras,hits);return
    a=v[len(tiles)]
    for h in sorted(set(avail)):
     if (h>=24)!=(a>=24):continue
     nxt=avail[:];nxt.remove(h)
     for u in blocks[a,h]:
      if Y&u:continue
      delta=Y|inside&u
      if delta.bit_count()<=8 and repeat_ok(delta):
       go(inside|u,delta,nxt,tiles+[u])
   go(0,0,R,[])
 return n,left,dict(hits)
def from_input():
 import lih_structure as j
 core=[j.prod([4*j.core[u]+k for k,u in enumerate(x)])for x in C]
 assert len(set(core))==256 and set(core)<=set(j.known)
 assert all(compat[i]==bits(h for h,t in enumerate(core)if not j.parity(t,v))for i,v in enumerate(core))
 d=Counter(bits(i for i,z in enumerate(core)if j.parity(z,v))for v in set(j.known)-set(core))
 signed=[bits(i for i,h in enumerate(C)if (h[a],h[a+1])not in Q)for a in [0,2]for Q in eq]
 assert len(set([v for v,c in checks]+signed))==132
 assert all(d[z]==c for z,c in checks) and all(d[z]==2 for z in signed)and d[0]==14
 assert sum(d.values())==374 and len(d)==133
 return dict(ordinary=256,single=dict(Counter(c for z,c in checks)),signed=36,neutral=14)
def audit(keys):
 blocks,extras=planes()
 out=patterns()
 out["raw"]=from_input()
 out['packing']={}
 for key in keys:
  t0=time.monotonic()
  source=load(dir0/('proj2-'+key+'.json'))
  n,left,q=verify_packing(source,blocks,extras)
  original=load(dir0/('deficit-'+key+'.json'))
  res={str(k):v for k,v in q.items()}
  print(key,n,left,res,round(time.monotonic()-t0,2),flush=True)
  assert not original['found']
  assert {'0:'+k:v for k,v in res.items()}==original['relaxed_gaps']
  out['packing'][key]=dict(prefixes=n,checked=left,gaps=q)
 if len(keys)==10:dump(dir0/'eleven-check.json',out)
if __name__=='__main__':audit(sys.argv[1:] or ['53','60','61','70','62','71','80','54','63','72'])
