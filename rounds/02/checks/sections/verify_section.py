from itertools import product,combinations
from collections import Counter
from pathlib import Path
import json
P=Path(__file__).resolve().parent
INCOMPLETE=[[0,17,34,51],[4,22,39,53],[9,24,43,58],[14,31,45,60],[8,16,44,52],[5,29,41,49],[2,26,38,62],[15,23,35,59],[18,21,27,28],[1,7,10,12],[50,55,56,61],[33,36,42,47],[6,13,37,46],[19,20,25,30],[48,54,57,63]]
def q(x):return sum(t!=0 for t in x)%2
def xyz(x):return (x//16,x//4%4,x%4)
def check_partial():
    U=range(4)
    Y=INCOMPLETE
    free=sorted(set(range(64)).difference(*Y))
    assert free==[3,11,32,40]
    def conflict(p,r):return q(xyz(p^r))
    assert len(set(sum(Y,[])))==60 and all(len(s)==4 and all(not conflict(i,j) for i,j in combinations(s,2)) for s in Y)
    assert [(i,j)for i,j in combinations(free,2) if not conflict(i,j)]==[(3,32),(11,40)]
    tests=[(k,x) for k in (1,2) for x in U]+[(I,J) for I,J in product(combinations(U,2),repeat=2) if 0 in I]
    def accept(p,test):
        b,c,d=xyz(p);v,u=test
        return (c==u if v==1 else d==u if v==2 else (c in v)==(d in u))
    witnesses=[[i for i,s in enumerate(Y) if all(accept(p,test) for p in s)] for test in tests]
    assert len(witnesses)==26 and all(witnesses)
    # Also enforce commutation within each of the 15 chosen groups, including the tests.
    def generators(t):
        a,b=t
        if a in (1,2):return {(0,0),(1,4),(a+1,b),(4-a,4)}
        return {(2,c) for c in a}|{(3,d) for d in b}
    assert all(len(generators(t))==4 for t in tests)
    for idx,s in enumerate(Y):
        G=[{(0,0),(1,b),(2,c),(3,d)} for (b,c,d) in map(xyz,s)]
        G+=[generators(t) for (t,slots) in zip(tests,witnesses) if slots[0]==idx]
        assert all(len(g&h)%2==0 for g,h in combinations(G,2))
    return dict(holes=free,assignments=[a[0] for a in witnesses],tests=len(tests),tiles=len(Y))

# A subspace T of head-only directions has <= 2 dimensions in the cases below.
# Masks: bit i is the i-th coordinate of a letter. AB=3, AC=5, ...
def Q(v):return sum(bool((v>>(2*i))&3) for i in range(4))%2
def pol(u,v):return Q(u)^Q(v)^Q(u^v)
def coord(mask):return sum(3<<(2*i) for i in range(4) if mask>>i&1)
def log2(n):
    assert n>0 and n&(n-1)==0
    return n.bit_length()-1
def transversals(d):
    pop=[x for x in range(1,256) if not Q(x)]
    if d==0:yield (0,)
    if d==1:
        for x in pop:yield (0,x)
    if d==2:
        for x,y in combinations(pop,2):
            if x^y>y and not Q(x^y):yield (0,x,y,x^y)
def check_middle():
    hist={}
    # Masks specifying (i) the two positions a test uses and (ii) the
    # non-affine part after eliminating the tail with the equation on P.
    pos=(5,10,9,6,3,12)
    quads=(10,5,6,9,15,15)
    def bn(d):return 16>>d
    for j in (2,3,4):
        top=Counter()
        seen=Counter(); nn=0
        for T in transversals(4-j):
            nn+=1
            H=[x for x in range(256) if not any(pol(x,y) for y in T)]
            assert log2(len(H))==4+j
            def proj(mask):return {z&coord(mask) for z in H}
            dims={m:log2(len(proj(m))) for m in (0,3,5,6,9,10,12,15)}
            # A nonzero polar rank 2k bounds the absolute bias by 2^-k.
            k={m:(dims[m]-m.bit_count()) for m in dims}
            assert all(0<=k[m]<=4 for m in k)
            # A binary test restricts to a constant on the head-only
            # directions or the density could not exceed 1/2.
            can=[True]*4+[any(all(not pol(z,y) for y in T) for z in range(256)
                 if sum((1<<i) for i in range(4) if (z>>(2*i))&3)==p) for p in pos[4:]]
            card=[1<<(4-dims[p^15]) for p in pos]
            for mask in range(1,64):
                active=[s for s in range(6) if mask>>s&1]
                if not all(can[s] for s in active):continue
                if any(bn(k[quads[s]])+bn(k[quads[t]])+bn(k[quads[s]^quads[t]])<=16 for s,t in combinations(active,2)):continue
                d=max(4,(16-max(0,min(bn(k[quads[s]]) for s in active)))//2)
                cost=sum(card[s] for s in active)
                # Check the hypotheses of Orchard.middle_cap on every surviving case.
                nums=[sum(s<4 and k[quads[s]]==rank for s in active) for rank in range(3)]
                a,b,c=nums
                e=sum(card[s] for s in active if s>=4)
                assert cost==4*a+2*b+c+e and a<=1 and b<=2 and (a==0 or not b) and c<=2
                assert e==0 or (a==0 and c==0 and e<=5 and (b==0 or e<=2))
                assert c+e==0 or d>=6
                top[d]=max(top[d],cost)
                seen[d]+=1
                if cost>d:raise AssertionError((j,T,dims,card,active,cost,d,can))
        hist[j]=dict(head_spaces=nn,top=dict(top),allowed=dict(seen))
    return hist

def rank2(rows):
    E={}
    for y in rows:
        while y:
            b=y.bit_length()
            if b in E:y^=E[b]
            else:
                E[b]=y
                break
    return len(E)
def check_sparse():
    # One side of a single test, all 16 point pairs. Any 10 force
    # a nontrivial element of the radical in the difference space.
    pairs=[(1<<x)|(16<<y) for x,y in product(range(4),repeat=2)]
    low=min(rank2(v^p[0] for v in p) for p in combinations(pairs,10))
    assert low==5
    # Nine projected directions, two orientations each, in a binary class.
    acc=[x+4*y for x,y in product(range(1,4),repeat=2)]
    mx=max(2*sum(pol(z,v)==b for v in acc) for z in range(1,16) for b in (0,1))
    assert mx==12
    # Composition upper bound if the centered rank is at most 6.
    # If there are two full single classes, they must overlap and neither can
    # have 10 entries in the presence of a binary class. At most two are full.
    # A full binary class plus a full single of >=10 also breaks this when
    # the singles total >=35. The lemma in the article handles that case.
    top=0
    for H in product(range(17),repeat=4):
        if sum(H)<35:continue
        complete=sum(x>=9 for x in H)
        if complete>=3 or complete>1 and max(H)>=10:continue
        p=24 if max(H)>=10 else 30
        top=max(top,sum(H)+p)
    assert top==64
    return dict(ten_point_min_dimension=low,binary_cap=mx,max_count=top)
def check_raw(path):
    from hashlib import sha256
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()=='86da70308552850a56045fdae64003b3760980d8b365056306802e18f9999d6f'
    terms=json.loads(raw)
    U=range(4); C=(0,1,2,5)
    def convert(tokens):
        x=z=0
        for a,t in tokens:
            i=4*(3 if t==4 else C[t])+a
            x^=1<<(i//2)
            z^=(1<<((i+1)//2))-1
        return ''.join('IXZY'[((x>>p)&1)+2*((z>>p)&1)] for p in range(12))
    G=[set(enumerate(x)) for x in product(U,repeat=4)]
    for pair in [(0,2),(1,3),(0,3),(1,2)]:
        for a,b in product(U,repeat=2):
            t=dict(zip(pair,(a,b)))
            G.append({(i,t.get(i,4)) for i in U})
    for a,b in [(0,1),(2,3)]:
        for I,J in product(combinations(U,2),repeat=2):
            if 0 in I:G.append({(a,c)for c in I}|{(b,d)for d in J})
    labels=[convert(s) for s in G]
    assert len(set(labels))==356 and all(z in terms for z in labels)
    for i,j in combinations(range(len(G)),2):
        assert len(G[i]&G[j])%2==sum(s!=t and 'I'not in (s,t) for s,t in zip(labels[i],labels[j]))%2
    return dict(terms=len(terms),used=len(labels),pairs=len(G)*(len(G)-1)//2)
def check_full():
    # Orthogonality, dimensions and projected pair-type counts.
    for x in range(256):
        assert (x==0)==all(pol(x,z)==0 for z in (1<<i for i in range(8)))
    m=0
    for x in range(16):
        for y in range(16):
            assert Q(x^y)==(int(x%4!=y%4)^int(x//4!=y//4))
    # 6 permutations cannot cover all 18 binary tests, even in the absence
    # of other constraints. Normalize by composing with the first inverse.
    from itertools import permutations
    from functools import reduce
    from operator import or_
    pairs=list(combinations(range(4),2))
    perms=[sum(1<<(6*(i-1)+pairs.index(tuple(sorted((p[0],p[i]))))) for i in (1,2,3)) for p in permutations(range(4))]
    m=max(reduce(or_,a,perms[0]).bit_count() for a in combinations(perms[1:],5))
    assert m==17
    return dict(best_six=m)
if __name__=='__main__':
    import sys
    if not __debug__:raise SystemExit('Use python without -O')
    src=Path(sys.argv[1]) if len(sys.argv)>1 else P/'data'/'lih_jw.json'
    ret=dict(input=check_raw(src),partial=check_partial(),head=check_full(),sparse=check_sparse(),middle=check_middle())
    print(json.dumps(ret,sort_keys=True,indent=2))
