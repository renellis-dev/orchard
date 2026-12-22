"""Seven options for eleven points. Separate from the 49-option LiH instance."""
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
from functools import lru_cache
V=list(product((0,1),(2,3),(4,5)))+[(2*i,2*i+1,6) for i in range(3)]
def mask(p):return sum(1<<i for i in p)
def bits(m):
 while m:
    b=m&-m;yield b.bit_length()-1;m^=b
def cand(N=24,q=9):
 for t in range(N-2*q,-1,-1):
  for a,b,c in combinations_with_replacement(range(max(0,q-t),N-t+1),3):
   if a+b+c+t!=N:continue
   for u,v,w in product(range(1+a//2),range(1+b//2),range(1+c//2)):
    if u+v+w<q:continue
    if a==b and u>v or b==c and v>w:continue
    yield (u,a-u,v,b-v,w,c-w,t)
def normalized(v):
 return tuple(x for a,b,c in sorted((v[i]+v[i+1],min(v[i],v[i+1]),max(v[i],v[i+1]))for i in (0,2,4)) for x in (b,c))+(v[6],)
T=[mask(z)for z in V]
CAP=[z.bit_count() for z in range(128)]
GOOD=[all(t&z for t in T)for z in range(128)]
MIN=[min(CAP[t&~z] for t in range(128)if GOOD[t])for z in range(128)]
choose=[[mask(t)for t in combinations(range(7),k)]for k in range(8)]
def rows(N):
 for sizes in cand(N,3):
    if max(sizes)>7:continue
    order=[]
    while len(order)<7:
        def measure(v):
            return (sum(sizes[i]for i in v),sum(i not in order for i in v),sum(sizes[i]for i in v if i not in order))
        a=min((v for v in V if any(x not in order for x in v)),key=measure)
        order.extend(sorted([i for i in a if i not in order],key=lambda j:sizes[j]))
    rem=[[]for i in order]
    for d,i in enumerate(order):
        for v in V:
            if i not in v:continue
            a,b=[j for j in v if j!=i]
            r=sum(sizes[j]for j in [a,b] if order.index(j)>d)
            if r<3:rem[d].append((a,b,r))
    cells=[0]*7
    def fill(d):
        if d==7:yield tuple(cells);return
        i=order[d]
        for t in choose[sizes[i]]:
            if any(MIN[cells[a]|cells[b]|t]>r for a,b,r in rem[d]):continue
            cells[i]=t;yield from fill(d+1);cells[i]=0
    yield from fill(0)

from itertools import permutations
def symmetries():
 for p in permutations(range(3)):
    for g in product((0,1),repeat=3):
        yield tuple(2*p[i]+(j^g[i])for i in range(3)for j in (0,1))+(6,)
SYM=list(symmetries())
def rowcanon(a):
 out=[tuple(sorted(a[2*i:2*i+2]))for i in range(3)]
 return tuple(sorted(out))+(a[6],)
def canonical(lst):
 def direction(i):
    vals=[]
    for p in SYM:
        z=[[]for _ in range(7)]
        for q in lst:z[q[i]].append(p[q[1-i]])
        vals.append(rowcanon(tuple(tuple(sorted(v))for v in z)))
    return min(vals)
 return min(direction(0),direction(1))
def represent(n):
 S=set()
 for t in rows(n):
    v=tuple((j,x)for j,q in enumerate(t)for x in bits(q))
    S.add(canonical(v))
 assert n==9
 return [tuple((j,k)for j,row in enumerate(sum(d[:3],())+(d[3],))for k in row)for d in sorted(S)]

def toy():
 # Verify the marginal symmetry reduction by exhaustive compositions.
 for k,q in [(8,3),(9,3),(22,9)]:
    def weak(n,bins):
        if bins==1:yield (n,);return
        for i in range(n+1):
            for v in weak(n-i,bins-1):yield (i,)+v
    assert set(normalized(x)for x in weak(k,7)if all(sum(x[j]for j in t)>=q for t in V))==set(cand(k,q))
 assert MIN[0]==3 and GOOD[67]
 assert not list(rows(8))
 roots=represent(9)
 assert len(roots)==9
 print('number after sorting lengths',sum(1 for _ in rows(9)))
 assert set(cand(22))=={(3,3,3,3,3,3,4),(3,3,3,3,3,4,3)}
 # An option in the last two directions hits a subset of 121 ordered pairs.
 FULL=(1<<121)-1
 labels=list(product(range(7),repeat=2))
 hit={z:mask(i for i,(u,v)in enumerate(product(V,repeat=2))if z[0]in u and z[1]in v)for z in labels}
 def meet(Z):
    h=0
    for z in Z:h|=hit[z]
    return h
 # Pre-compute all three-cell sets meeting any demanded bit.
 tr=[meet(q)for q in combinations(labels,3)]
 bit=[0]*121
 for i,p in enumerate(tr):
    for j in bits(p):bit[j]|=1<<i
 @lru_cache(None)
 def three(need):
    ok=(1<<len(tr))-1
    for j in bits(need):
        ok&=bit[j]
        if not ok:break
    return ok
 def fits(need,t):
    if t==3:return bool(three(need))
    assert t==4
    if not need:return True
    return any(three(need&~p)for p in hit.values()if p&(need&-need))
 sub=list(combinations(range(9),3))
 stats={}
 for t in (3,4):
    count=[0]*4
    for root in roots:
        assert meet(root)==FULL
        parts={p:meet(root[j]for j in p)for p in sub}
        for I,a in parts.items():
          for J,b in parts.items():
            if not set(I).isdisjoint(J):continue
            c=parts[tuple(sorted(set(range(9))-set(I)-set(J)))]
            count[0]+=1
            for i in bits(three(FULL&~(b|c))):
                count[1]+=1
                x=tr[i]
                first=FULL&~(a|x)
                if not fits(first,t):continue
                count[2]+=1
                for j in bits(three(FULL&~((a&x)|c))):
                    if not fits(first|(FULL&~(b|tr[j])),t):continue
                    count[3]+=1
    print('star',t,count)
    stats[t]=count
    assert not count[3]
 # Explicit 23-box upper construction.
 boxes=set()
 for j in (0,1,2):
    for t in product([2*j,2*j+1],repeat=3):
        if j==2 or sum(t)%2==0:boxes.add(t)
 for i,j in enumerate([2,0,0]):
    for a in [2*j,2*j+1]:
        t=[6,6,6];t[i]=a;boxes.add(tuple(t))
 boxes.add((6,6,6))
 assert len(boxes)==23
 checked=Counter(sum(t in boxes for t in product(*p))for p in product(V,repeat=3))
 assert 0 not in checked and sum(checked.values())==1331
 print('PASS 3,9,23',checked)
 return dict(roots=roots,pruning=stats,boxes=sorted(boxes),multiplicity=dict(checked))
if __name__=='__main__':toy()
