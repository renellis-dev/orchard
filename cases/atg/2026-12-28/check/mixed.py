"""Exact checks of the asymmetric selection and packing in note E.

All support calculations below use W-words.  The random number generator
only selects fixed, reproducible integer test inputs.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import combinations,product
from math import comb,ceil,isqrt
from random import Random
from bounds import h, log2

def entropy_cases():
    # (i/n, comparison of h(i/n) with j/k).
    def positive(i,n,j,k):
        return (n**n)**k > (i**i*(n-i)**(n-i))**k * 2**(j*n)
    def negative(i,n,j,k):
        return (n**n)**k < (i**i*(n-i)**(n-i))**k * 2**(j*n)
    assert positive(2,5,19,20) and positive(1,5,14,20)
    assert negative(73,200,19,20) and negative(54,200,17,20)
    assert positive(1,3,55,60) and negative(1,3,19,20)
    u=Q(71,200)
    v=(3*h(u)+h(2*u))/4
    dv=(3*log2((1-u)/u)+2*log2((1-2*u)/(2*u)))/4
    hi=max((v-dv*u).b,(v+dv*(Q(1,2)-u)).b)
    assert hi<Q(9211,10000)<Q(37,40)
    assert Q(17)+Q(3,4)*2==Q(37,40)*20
    lo,hi=Q(36355128964303,10**14),Q(36355128964304,10**14)
    assert (h(lo)-h(2*lo)).b < Q(1,10) < (h(hi)-h(2*hi)).a
    lb=(19-20*h(hi)).a
    ub=(19-20*h(lo)).b
    assert Q('0.08816805737') < lb < ub < Q('0.08816805738')
    print('E  exact-rate enclosure 0.08816805737 < e < 0.08816805738')
    print('E  target entropy inequalities verified by integer powers')
    print('E  t=3/4, g(t) at u=71/200',v.show(),'tangent slope',dv.show())
    print('E  modular extra-copy exponent >',Q(37,40)*20-20*Q(9211,10000),
          'for the negative target')

def masks(positions,k):
    return [sum(1<<j for j in s) for s in combinations(positions,k)]

def packing(groups,m,d,U):
    # A group consists of the edges at one third vertex. Replicate the
    # groups exactly as in the copy estimate, before rounding anything.
    T=sum(map(len,groups))
    assert T>0 and max(map(len,groups))<=U
    J=ceil(m*(d+U)/T)
    pool=iter((j,g) for j in range(J) for g in groups)
    left={}; right={}; last={}
    for b in range(m):
        r=0
        while r<d:
            j,g=next(pool)
            z=g[0][2]
            assert (j,z) not in last
            last[j,z]=b
            for x,y,w in g:
                assert z==w
                if r<d:
                    assert (j,x) not in left and (j,y) not in right
                    left[j,x]=b,r
                    right[j,y]=b,r
                    r+=1
    return J,left,right,last

def trial(n,n1,n2,P,seed,assisted=False):
    n3=n-n1-n2
    V1,V2,N=comb(n,n1),comb(n,n2),comb(n,n3)
    M=min(V1,V2)
    L=V1*comb(n-n1,n2)
    Delta=L//M
    assert L==Delta*M and 16*Delta<P<32*Delta and all(P%k for k in range(2,isqrt(P)+1))
    l=ceil(Q(N,M)) if assisted else 1
    assert l<=Delta
    M,V1,V2,L=(l*m for m in (M,V1,V2,L))
    assert not assisted or N<=M<N*2
    X=masks(range(n),n1);Y=masks(range(n),n2);Z=masks(range(n),n3)
    allbits=(1<<n)-1
    edges=[((x,r),(allbits-x-z,r),z) for x in X for z in Z if not x&z for r in range(l)]
    assert len(edges)==L
    for i,v in enumerate((V1,V2,N)):
        deg=Counter(e[i] for e in edges)
        assert len(deg)==v and set(deg.values())=={L//v}
    # Digits 0 and 1 in base 3. S always stays below P/2.
    S={0}
    place=1
    while 2*(max(S)+place)<P:
        S.update(x+place for x in list(S))
        place*=3
    assert all(x==y for x in S for y in S if ((x+y)*pow(2,-1,P))%P in S)
    rng=Random(seed)
    best=None
    U=4*(1+Q(M,N))
    for t in range(180):
        h=[rng.randrange(P) for _ in range(n)]
        v,a,b=(rng.randrange(P) for _ in range(3))
        def val(mask):
            return sum(h[i] for i in range(n) if mask>>i&1)
        A={(x,r) for x in X for r in range(l) if (a+val(x)+r*v)%P in S}
        B={(y,r) for y in Y for r in range(l) if (b+val(y)-r*v)%P in S}
        C={z for z in Z if ((a+b+sum(h)-val(z))*pow(2,-1,P))%P in S}
        survives=[e for e in edges if e[0] in A and e[1] in B and e[2] in C]
        deg=[Counter(e[i] for e in survives) for i in range(3)]
        keep=[(x,y,z) for x,y,z in survives if deg[0][x]==deg[1][y]==1 and deg[2][z]<=U]
        groups=defaultdict(list)
        for x,y,z in keep:groups[z].append((x,y,z))
        if not keep:continue
        score=(len(keep),len(keep)-len(groups))
        if not best or best[0]<score:
            best=(score,t,groups)
    score,t,groups=best
    T=score[0]
    assert T>=Q(L*len(S),2*P*P)
    assert len(set(x for g in groups.values() for x,y,z in g))==T
    assert len(set(y for g in groups.values() for x,y,z in g))==T
    if not assisted: assert T>len(groups) and max(map(len,groups.values()))>1
    m,d=7,4
    # Use the attained maximum as U, which can be better than the bound.
    J,left,right,last=packing(list(groups.values()),m,d,max(map(len,groups.values())))
    answer=Counter()
    for x,y,z in edges:
        for j in range(J):
            if (j,x) in left and (j,y) in right and (j,z) in last:
                answer[left[j,x],right[j,y],last[j,z]]+=1
    assert answer==Counter(((b,k),(b,k),b) for b in range(m) for k in range(d))
    print('E  selection', (n,n1,n2,n3),'extra pair size',l,'edges',L,
          'kept',T,'third loads',sorted(map(len,groups.values())),
          'trial',t,'copies',J,'exact output',m,d)

def exhaustive_packing():
    seen=0
    for size in range(1,5):
        for loads in product(range(1,5),repeat=size):
            groups=[[( (b,j),(j,b),b) for j in range(d)] for b,d in enumerate(loads)]
            for m,d in product(range(1,6),repeat=2):
                J,left,right,last=packing(groups,m,d,max(loads))
                assert set(left.values())==set(right.values())==set(product(range(m),range(d)))
                assert len(left)==len(right)==m*d and set(last.values())==set(range(m))
                seen+=1
    print('E  small packing instances',seen)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    entropy_cases()
    trial(12,5,5,337,91)
    trial(9,2,2,337,802,True)
    exhaustive_packing()
    print('All mixed-label checks passed.')
