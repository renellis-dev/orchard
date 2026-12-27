"""Check note G using exact rational arithmetic, including both errors.
star.py concerns the different five-site rank hypothesis of note A.
"""
from fractions import Fraction as Q
from math import prod
from random import Random
from itertools import product
from bounds import IV,h,log2,iv

def eye(d):
    return [[Q(i==j) for j in range(d)] for i in range(d)]

def mm(a,b):
    return [[sum(t*y for t,y in zip(r,c)) for c in zip(*b)] for r in a]

def kron(a,b):
    return [[x*y for x in r for y in s] for r in a for s in b]

def tmat(ms):
    a=[[1]]
    for m in ms:a=kron(a,m)
    return a

def pivots(rows,cols=None):
    m=[list(map(Q,r)) for r in rows]
    count=0
    for j in range(len(m[0]) if cols is None else cols):
        t=next((i for i in range(count,len(m)) if m[i][j]),None)
        if t is None:continue
        m[t],m[count]=m[count],m[t]
        d=m[count][j]
        m[count]=[x/d for x in m[count]]
        for i,r in enumerate(m):
            if i!=count and r[j]:
                m[i]=[x-r[j]*y for x,y in zip(r,m[count])]
        count+=1
        if count==len(m):break
    return m[:count]

def left_inverse(A):
    n=len(A[0])
    M=pivots([r+s for r,s in zip(A,eye(len(A)))],n)
    assert [r[:n] for r in M]==eye(n)
    L=[r[n:] for r in M]
    assert mm(L,A)==eye(n)
    return L

def cover(U,dims,t,rng):
    """Induction of Lemma 4. Simultaneous specialization by finite trials.
    The proof uses a nonzero polynomial over an infinite field, no trial cap.
    """
    if not dims:return [[]]
    m=dims[0]; b=prod(dims[1:]); blocks=[[] for _ in range(m)]
    U=pivots(U)
    assert len(U)*t>=m*b
    for row in U:
        i=next(j for j,x in enumerate(row) if x)//b
        blocks[i].append(row[i*b:(i+1)*b])
    good=[i for i,B in enumerate(blocks) if 2*t*len(B)>=b]
    assert 2*t*len(good)>=m and sum(map(len,blocks))==len(U)
    trials=[cover(blocks[i],dims[1:],2*t,rng) for i in good]
    k=max(map(len,trials))
    def passed(local):
        for i in good:
            images=[r for ms in local for r in mm(blocks[i],tmat(ms))]
            if len(pivots(images))<b:return False
        return True
    local=max(trials,key=len)
    if not passed(local):
        for r in range(120):
            local=[[[[rng.randint(-5,5) for _ in range(d)] for _ in range(d)]
                        for d in dims[1:]] for _ in range(k)]
            if passed(local):break
        else:raise ArithmeticError('simultaneous specialization not found')
    out=[]
    for first in range(0,m,len(good)):
        p=[[0]*m for _ in range(m)]
        for j,i in enumerate(good):
            if first+j<m:p[i][first+j]=1
        for ms in local:out.append([p]+ms)
    images=[r for ms in out for r in mm(U,tmat(ms))]
    assert len(pivots(images))==m*b
    assert len(out)<=2**(len(dims)*(len(dims)+1)//2)*t**len(dims)
    return out

def instance(dims,block,seed):
    # An integral tensor X with its first flattening equal to the identity.
    # Build a single dyadic image P of X, with high and low errors sharing
    # some coordinates. A purposely deficient rank tests the recovery.
    N=prod(dims);assert N%block==0
    rng=Random(seed)
    c=(N-1).bit_length()+1
    q=1<<c
    X=eye(N)
    P=[[Q(0)]*N for i in range(N)]
    Z=[[0]*N for i in range(N)]
    order=list(range(N));rng.shuffle(order)
    for r in range(0,N,block):
        for a,i in enumerate(order[r:r+block]):
            for b,j in enumerate(order[r:r+block]):
                P[i][j]=Q(q)**(b-a)+(Q(1,q)**(1+a) if b==block-1 else Q(0))
                if b>a:Z[i][j]=-q**(b-a-1)
    L=[[X[i][j]-P[i][j]-q*Z[i][j] for j in range(N)] for i in range(N)]
    assert max(abs(x) for r in L for x in r)<=Q(1,q)
    assert any(Z[i][j] and L[i][j] for i,j in product(range(N),repeat=2))
    assert len(pivots(P))==N//block
    assert all(x.denominator&(x.denominator-1)==0 for r in P for x in r)
    maps=cover(P,dims,block,rng)
    stack=[r for ms in maps for r in mm(P,tmat(ms))]
    inverse=left_inverse(stack)
    out=[[Q(0)]*N for i in range(N)]
    for j,ms in enumerate(maps):
        centre=[r[j*N:(j+1)*N] for r in inverse]
        term=mm(mm(centre,P),tmat(ms))
        out=[[u+v for u,v in zip(r,s)] for r,s in zip(out,term)]
    assert out==X
    return len(maps)


def finite_counts(d,e,n):
    from math import comb
    a,b=d*e-1,d-1
    R=sum(comb(n,h)*min(a**h,b**(n-h)*e**n) for h in range(n+1))
    return R, ((d*e)**n+R-1)//R

def exact_star(d,e,n):
    # G (11). Supply positions are indexed in three independent lists.
    # The local matrices are assembled first. Then contract on actual
    # nonzero coefficients of the original power, and take a left inverse.
    a,b=d*e-1,d-1
    F,G=d**n,e**n
    R,J=finite_counts(d,e,n)
    N=F*G
    blocks=[]
    cdim=fdim=gdim=0
    for word in product([0,1],repeat=n):
        h=sum(word)
        A,B=a**h,b**(n-h)
        blocks.append((cdim,fdim,gdim,A,B))
        cdim+=A; fdim+=B; gdim+=A*B
    assert (cdim,fdim,gdim)==(N,F,(a+b)**n)
    assert sum(min(A,B*G) for _,_,_,A,B in blocks)==R
    U=[[[0]*fdim for _ in range(F)] for _ in range(J)]
    V=[[[0]*gdim for _ in range(G)] for _ in range(J)]
    keep=[]; pos=0
    for copy in range(J):
        for base,lbase,rbase,A,B in blocks:
            for l in range(B):
                s=1+copy*F+lbase+l
                for j in range(F):
                    U[copy][j][lbase+l]=s**j
            count=[0]*G
            for i in range(min(A,B*G,N-pos)):
                col=pos%G
                l=count[col]
                assert l<B
                V[copy][col][rbase+i*B+l]=1
                count[col]+=1
                keep.append((copy,base+i))
                pos+=1
    assert pos==N
    # Fill the J*N center rows of the product images from scratch.
    images=[[[0]*N for _ in range(N)] for _ in range(J)]
    for copy in range(J):
        for base,lbase,rbase,A,B in blocks:
            for i,l in product(range(A),range(B)):
                for col in range(G):
                    val=V[copy][col][rbase+i*B+l]
                    if not val:continue
                    for r in range(F):
                        images[copy][base+i][r*G+col]+=val*U[copy][r][lbase+l]
    kept=[images[j][i] for j,i in keep]
    # Invert in blocks of columns instead of instantiating one huge matrix.
    for col in range(G):
        sub=kept[col::G]
        assert len(sub)==F and all(not value or i%G==col
                                    for row in sub for i,value in enumerate(row))
        inv=left_inverse([row[col::G] for row in sub])
        # Each entry of inv is a center coefficient for the associated copy
        # and input row. All unused rows have center coefficient zero.
        assert mm(inv,sub)==eye(N)[col::G]
    return J

def integral_network(sizes,labels):
    # Label capacities are already in whole bits. Compare a directed
    # incidence network with a direct enumeration of the original cuts.
    from collections import deque
    n=len(sizes)+1
    sink=n
    big=sum(sizes)+sum(labels.values())+1
    V=n+1+2*len(labels)
    res=[[0]*V for _ in range(V)]
    for i,u in enumerate(sizes):
        res[i+1][sink]=u
    for j,(E,w) in enumerate(labels.items()):
        a=n+1+2*j; b=a+1
        res[a][b]=w
        for i in E:
            res[i][a]=big; res[b][i]=big
    flow=0
    while True:
        parent={0:None}; todo=deque([0])
        while todo and sink not in parent:
            i=todo.popleft()
            for j,c in enumerate(res[i]):
                if c and j not in parent:parent[j]=i; todo.append(j)
        if sink not in parent:break
        x=sink; path=[]
        while x!=0:
            path.append((parent[x],x));x=parent[x]
        f=min(res[i][j] for i,j in path)
        for i,j in path:
            res[i][j]-=f;res[j][i]+=f
        flow+=f
    def cut(S):
        return (sum(u for i,u in enumerate(sizes,1) if i not in S)+
                sum(w for E,w in labels.items() if E&S and E-S))
    cuts=[cut({i for i in range(1,n) if (j>>(i-1))&1}) for j in range(1<<(n-1))]
    assert flow==min(cuts)
    return flow

def path_reduction():
    # Check one-column minimization by comparing all possible integer
    # columns with the extreme ones (three exponents on a quarter grid).
    from itertools import combinations
    from math import isqrt
    def quarter_interval(v):
        den=10**13
        a=isqrt(isqrt(v*den**4))
        assert a**4<=v*den**4<(a+1)**4
        return a,a+int(a**4!=v*den**4)
    rng=Random(920031)
    tests=0
    for m in [2,3,4]:
        for D in range(m,m+8):
            cols=[]
            for cuts in combinations(range(1,D),m-1):
                vals=tuple(b-a for a,b in zip((0,)+cuts,cuts+(D,)))
                assert sum(vals)==D and min(vals)>=1
                cols.append(vals)
            for exp in [1,2,3,4]:
                weights=[rng.randint(1,70) for _ in range(m)]
                def score(v):
                    pair=[quarter_interval(w*k**exp) for w,k in zip(weights,v)]
                    return sum(x for x,y in pair),sum(y for x,y in pair)
                candidates=[score(c) for c in cols if max(c)==D-m+1]
                for c in cols:
                    value=score(c)
                    if max(c)!=D-m+1:
                        # For the linear case ties are possible.
                        assert min(x for x,y in candidates)<=value[1]
                    tests+=1
    print('G  integer column comparisons',tests)
    for k in range(1,11):
        s=[k+1-i for i in range(1,k+1)]
        constant=max(Q(j-1,1)/sum(Q(1,t) for t in s[:j]) for j in range(1,k+1))
        assert constant==max(Q(mask.bit_count()-1,1)/
                  sum(Q(1,s[i]) for i in range(k) if (mask>>i)&1)
                  for mask in range(1,1<<k))
        if k<=3:assert constant==[0,Q(2,3),Q(6,5)][k-1]

def sharp_star():
    from itertools import combinations
    # Edge covers for all concise bipartite supports of size <= 4 by 4.
    count=0
    for n,m in product(range(2,5),repeat=2):
        all_edges=list(product(range(n),range(m)))
        for mask in range(1<<(n*m)):
            ns=[0]*n;ms=[0]*m;eds=[]
            for k,(i,j) in enumerate(all_edges):
                if (mask>>k)&1:
                    ns[i]+=1;ms[j]+=1;eds.append((i,j))
            if min(ns+ms)==0: continue
            keep=[]
            for i,j in eds:
                if ns[i]>1 and ms[j]>1:ns[i]-=1;ms[j]-=1
                else:keep.append((i,j))
            assert all(ns[i]==1 or ms[j]==1 for i,j in keep)
            assert len(keep)==sum(ns)
            assert min(ns+ms)==1 and sum(ns)==sum(ms)<=m+n-2
            count+=1
    print('G  bipartite supports',count)
    p=log2(6)/log2(21)
    # p>1/2. Binary entropy is decreasing on this interval.
    assert Q(1,2)<p.a<=p.b<1
    entropy=IV(h(p.b).a,h(p.a).b)
    cost=2-entropy-(1-p)*log2(3)
    cost.inside('0.37054657130','0.37054657131')
    print('G  worst exponent for leaf sizes 4 and 2',cost.show())
    for d,e,expected in [(2,4,[2,3,3,6,64785]), (4,2,[3,4,6,42,1303715101884])]:
        js=[finite_counts(d,e,n)[1] for n in (1,2,3,10,100)]
        assert js==expected
        print('G  exact counts',(d,e),js)
    for d,e,n in ((2,2,1),(2,3,2),(2,4,2),(4,2,1),(4,2,2),(3,3,2)):
        assert exact_star(d,e,n)==finite_counts(d,e,n)[1]
    print('G  exact local matrix constructions',6)
    rng=Random(7334301)
    checked=0
    for k in range(2,7):
        for _ in range(100):
            edges={frozenset(subset):rng.randrange(6) for t in range(2,k+2)
                   for subset in combinations(range(k+1),t) if rng.randrange(6)<=1}
            integral_network([rng.randrange(7) for _ in range(k)],edges)
            checked+=1
    print('G  flow and cut comparisons',checked)
    path_reduction()

def run():
    if not __debug__:raise RuntimeError('Run without -O')
    for dims,b in [((2,2),2),((2,3),3),((3,2,2),2),((2,2,2,2),4)]:
        counts=[instance(dims,b,i) for i in range(4)]
        assert all(i>=b for i in counts)
        print('G  leaf dimensions',dims,'input rank',prod(dims)//b,
              'recovered rank',prod(dims),'images used',counts)
    p=1-iv(2)/log2(7)
    p.inside('0.28758562578395564','0.28758562578395565')
    a=Q('0.28758562578395564')
    b=Q('0.28758562578395565')
    assert 0<a<b<Q(1,2)
    val=IV(1-h(b).b,1-h(a).a)
    val.inside('0.13441801614','0.13441801615')
    print('G  example exponent',val.show())
    sharp_star()
    print('All star-target recovery checks passed.')

if __name__=='__main__':
    run()
