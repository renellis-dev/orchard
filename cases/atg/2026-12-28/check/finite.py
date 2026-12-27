"""Finite tests separate from proofs. Only standard Python 3.10+ is needed."""
from __future__ import annotations
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial
from random import Random

def rank(rows):
    """Fraction-free forward elimination."""
    A = [list(row) for row in rows]
    if not A: return 0
    r = 0
    for j in range(len(A[0])):
        p = next((i for i in range(r,len(A)) if A[i][j]),None)
        if p is None: continue
        A[r],A[p] = A[p],A[r]
        for i in range(r+1,len(A)):
            if A[i][j]:
                a,b = A[r][j],A[i][j]
                A[i] = [a*x-b*y for x,y in zip(A[i], A[r])]
        r += 1
        if r == len(A): break
    return r

def tensor_power(support, n=3):
    # Elementwise tensor powers grouped by the four sites. Coefficients are one.
    return {tuple(sum(b<<j for j,b in enumerate(word)) for word in zip(*terms)): 1
            for terms in product(support,repeat=n)}

K = 4
N = 3
S3 = list(permutations(range(N)))
DIMS = (1,2,1)            # partitions (3), (2,1), (1,1,1)
TYPES = range(len(DIMS))
def character(t,p):
    if t==0: return 1
    if t==1: return sum(i==x for i,x in enumerate(p))-1
    return (-1)**sum(p[i]>p[j] for i in range(N) for j in range(i+1,N))

def perm_word(p,w): return sum(((w>>i)&1)<<j for j,i in enumerate(p))
PERMS = {p:tuple(perm_word(p,w) for w in range(1<<N)) for p in S3}

def nonzero(a): return {x:c for x,c in a.items() if c}
def scale(a,k): return {x:k*v for x,v in a.items() if k*v}
def add(vectors):
    d = Counter()
    for a in vectors: d.update(a)
    return nonzero(d)
def permute(T,cut,p):
    pw=PERMS[p]
    return {tuple(pw[w] if (1<<i)&cut else w for i,w in enumerate(x)):c for x,c in T.items()}
def proj(T,cut,t):
    # Returns n! times the central projection, never a floating-point array.
    return add(scale(permute(T,cut,p),DIMS[t]*character(t,p)) for p in S3)

def live_types(T,cuts):
    branches = {():T}
    for cut in cuts:
        after = {}
        for labels,a in branches.items():
            pieces = [proj(a,cut,t) for t in TYPES]
            assert add(pieces)==scale(a,factorial(N))
            for t,b in enumerate(pieces):
                if b: after[labels+(t,)] = b
        branches = after
    assert add(branches.values())==scale(T,factorial(N)**len(cuts))
    return branches

def rank_at(T,S):
    left = sorted(set(tuple(w for i,w in enumerate(x) if (1<<i)&S) for x in T))
    right = sorted(set(tuple(w for i,w in enumerate(x) if not (1<<i)&S) for x in T))
    pos = {w:i for i,w in enumerate(left)}
    idx = {w:i for i,w in enumerate(right)}
    A = [[0]*len(right) for _ in left]
    for x,c in T.items():
        a,b = (tuple(w for i,w in enumerate(x) if bool((1<<i)&S)==take) for take in (True,False))
        A[pos[a]][idx[b]]=c
    return rank(A)

def schur():
    cuts=(1,2,4,7,3)   # four singleton cuts and the nested {0,1} cut
    w = tensor_power([x for x in product((0,1),repeat=4) if sum(x)==1])
    g = tensor_power([(0,0,0,0),(1,1,1,1)])
    c = tensor_power([(0,0,0,0),(1,1,0,0),(0,0,1,1)])
    # Orthogonality checked on seed and on invariant powers with nontrivial support.
    seed = {(1,2,4,0):1, (4,7,1,0):-2, (5,4,7,3):3}
    for cut in cuts:
        for x in TYPES:
            b = proj(seed,cut,x)
            for y in TYPES:
                assert proj(b,cut,y)==(scale(b,6) if x==y else {})
    for i,j in combinations(cuts,2):
        for s,t in product(TYPES,repeat=2):
            assert proj(proj(seed,i,s),j,t)==proj(proj(seed,j,t),i,s)
    crossing = []
    for name,T in [('W4',w),('D4(2)',g),('T0',c)]:
        for p in S3:
            assert permute(T,15,p)==T
        for t in TYPES:
            assert proj(T,8,t)==proj(T,7,t)
        branches=live_types(T,cuts)
        for labels,component in branches.items():
            assert component
            if T is w: assert all(i<2 for i in labels[:4]) and sum(labels[:4])<=N
            for t,cut in zip(labels,cuts):
                r=rank_at(component,cut)
                assert r>=DIMS[t] and r%DIMS[t]==0
        for s,t in product(TYPES,repeat=2):
            a=proj(proj(T,3,s),5,t)
            b=proj(proj(T,5,t),3,s)
            if a!=b: crossing.append((name,s,t,len(add([a,scale(b,-1)]))))
        print('A  exact Schur checks',name,'live tuples',len(branches))
    assert crossing
    print('A  noncommuting negative control on an invariant power',crossing[0])
    moves = []
    # Averages in the standard S3 representation are deliberately avoided.
    # Intersect one line with all translates to test the halving step directly.
    for a,b in product(range(-3,4),repeat=2):
        if a==b==0: continue
        v=(a,b,-a-b)
        possible=[p for p in S3 if rank((v,tuple(v[i] for i in p)))==2]
        assert possible
        moves.append(possible[0])
    print('A  moved standard-representation lines',len(moves))

def bitsums(basis):
    m=len(basis)
    for sel in product((0,1),repeat=m):
        yield tuple(sum(a*b for a,b in zip(col,sel)) for col in zip(*basis))

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def kron(a,b): return tuple(x*y for x in a for y in b)
def eye(n): return [tuple(int(i==j) for j in range(n)) for i in range(n)]
def product_basis(*args):
    a=[(1,)]
    for b in args:
        a=[kron(x,y) for x in a for y in b]
    return a

def short_rows(basis,cols):
    # All collisions, as used in Cube.lean, and one large fibre separately.
    assert rank(basis)==len(basis)
    bins={}
    for v in bitsums(basis):
        bins.setdefault(tuple(dot(v,z) for z in cols),[]).append(v)
    def diffs(fibre):
        return [tuple(x-y for x,y in zip(row,fibre[0])) for row in fibre[1:]]
    best=max(bins.values(),key=len)
    assert len(best) <= 2**rank(diffs(best))
    rows=[]
    for group in bins.values():
        for d in diffs(group):
            assert all(dot(d,z)==0 for z in cols)
            if rank(rows+[d])>len(rows): rows.append(d)
    assert 2**(len(basis)-len(rows)) <= len(bins)
    return rows

def arithmetic():
    rng=Random(20261228)
    v1=(1,1,0,0)
    v2=(1,0)
    v12=tuple(rng.randrange(-2,3) for _ in range(12))
    r1=short_rows(eye(4),[v1])
    r12=short_rows(product_basis(r1,eye(3)),[v12])
    r2=short_rows(eye(2),[v2])
    rows=product_basis(r12,r2,eye(2))
    assert rank(rows)==len(rows)>0
    def sample():
        def rand(m):return tuple(rng.randrange(-3,4) for _ in range(m))
        terms=[kron(v1,rand(12)),kron(v12,rand(4)),kron(kron(rand(12),v2),rand(2))]
        return tuple(map(sum,zip(*terms)))
    X,Z,E=sample(),sample(),sample()
    M=2**40
    L=tuple(F(x,M*max(map(abs,E))) for x in E)
    P=tuple(x-M*z-l for x,z,l in zip(X,Z,L))
    assert any(z and l for z,l in zip(Z,L))
    for w in rows:
        assert dot(w,P)==0
        assert abs(dot(w,L))<1 and abs(dot(w,X))<M
        assert dot(w,X)==M*dot(w,Z)==0
    print('A  nested short-row dimensions',len(r1),len(r12),len(r2),'root',len(rows))
    # Both strict hypotheses matter to the scalar roundoff lemma.
    assert M==0+M*1+0 and M!=0   # equality at the amplitude cutoff would fail
    assert 1==0+M*0+1 and 1!=0   # equality at the residual cutoff would fail

def bins_test(n=12,t=4):
    labels=[sum(1<<i for i in s) for s in combinations(range(n),t)]
    adj={i:[j for j in labels if not i&j] for i in labels}
    d=len(adj[labels[0]])
    assert {len(v) for v in adj.values()}=={d}
    rng=Random(139)
    for attempt in range(100):
        col={j:rng.randrange(4*d) for j in labels}
        good={j:[] for j in labels}
        decode={}
        for i,neighbors in adj.items():
            freq=Counter(col[j] for j in neighbors)
            for j in neighbors:
                if freq[col[j]]==1:
                    good[j].append(i)
                    decode[i,col[j]]=j
        m=sum(map(len,good.values()))
        if 4*m>=3*d*len(labels): break
    else: raise AssertionError('no successful assignment among finite test choices')
    chosen=[j for j in labels if 2*len(good[j])>=d][:(len(labels)+1)//2]
    assert len(chosen)==(len(labels)+1)//2
    rows=(d+1)//2
    local={(i,col[j]):(a,b) for a,j in enumerate(chosen)
           for b,i in enumerate(good[j][:rows])}
    out=Counter()
    for i,neighbors in adj.items():
        for j in neighbors:
            if (i,col[j]) not in local: continue
            a,b=local[i,col[j]]
            assert chosen[a]==j==decode[i,col[j]]
            out[a,b]+=1
    assert len(out)==len(chosen)*rows and set(out.values())=={1}
    print('C  direct conditional-bin check',n,t,'vertices per side',len(labels),
          'degree',d,'bins',4*d,'good edges',m,'output',len(chosen),rows)

def zero_count():
    # Replace one uniform input at a time over F_p, then lift the small-grid zeros.
    p,B=11,3
    pts=list(product(range(p),repeat=2))
    box=list(product(range(B),repeat=2))
    diffs=Counter(((a-c)%p,(b-d)%p) for a,b in box for c,d in box)
    unif=Counter(pts)
    def f(x,y):
        return (x[0]*y[0]-x[1]*y[1],x[0]*y[1])
    def prob(u,v):
        return F(sum(ux*vy for x,ux in u.items() for y,vy in v.items()
                     if all(t%p==0 for t in f(x,y))),sum(u.values())*sum(v.values()))
    a,b,c=prob(unif,unif),prob(diffs,unif),prob(diffs,diffs)
    assert a<=b<=c
    diffZ=Counter((a-c,b-d) for a,b in box for c,d in box)
    cl=F(sum(m*n for x,m in diffZ.items() for y,n in diffZ.items()
              if f(x,y)==(0,0)),len(box)**4)
    # The actual bound for this two-coordinate contraction is 2*(B-1)^2 < p.
    assert cl==c and 2*(B-1)**2<p
    # Three codimension-two components: x=0, y=0, and x0=y1=0.
    assert c<=F(2,B)**2
    print('D  exact grid probabilities',a,b,c)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    schur()
    arithmetic()
    bins_test()
    zero_count()
    print('All finite tests passed.')
