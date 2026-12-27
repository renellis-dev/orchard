"""Integer identities and negative controls for notes O and P."""
from math import gcd, isqrt
from collections import Counter
from itertools import product
from functools import lru_cache

def factors(m):
    return [d for d in range(2,m+1) if m%d==0 and all(d%i for i in range(2,isqrt(d)+1))]

def weights(m):
    w={0:1}
    for p in factors(m):
        h={(a+m//p)%m:-v for a,v in w.items()}
        assert not (h.keys()&w.keys())
        w.update(h)
    return w

def residues():
    count=0
    for m in range(2,128):
        w=weights(m)
        for g in range(1,m):
            if m%g==0:
                acc=Counter()
                for x,v in w.items():acc[x%g]+=v
                assert not any(acc.values())
        if factors(m)==[2] or factors(m)==[m]:
            for a in range(1-m//2,m//2):
                for b in range(1-m//2,m//2):
                    g=gcd(b,m)
                    z=g*(int(a%g==0)-int((a-m//2)%g==0))
                    assert z==m*int(a==b==0)
                    count+=1
    m,a,b=6,0,2
    assert sum(int((a+j*b)%m==0)-int((a+j*b)%m==m//2) for j in range(m))!=0
    print('O |',count,'prime/power-of-two projections, 126 divisor filters and a composite negative control.')

@lru_cache(None)
def triple(M):
    p=[d for d in range(M//4,M//2) if factors(d)==[d]]
    return next((a,b,M+1-a-b) for a in p for b in p if M+1-a-b in p)
@lru_cache(None)
def projection(k,L,elementary):
    if not elementary:
        M=1<<(16*k*L-1).bit_length()
        primes=triple(M)
        assert sum(primes)==M+1 and min(primes)>2*k*L+1
        return [(m,1,{0:1,m//2:-1},sgn) for m,sgn in
                [(M,-1)]+[(a,1) for a in primes]]
    def seek(m):
        w=weights(m)
        for r in range(1,m):
            if all((r*j)%m not in w for j in range(-k*L+1,k*L) if j):
                return m,r,w
    a=None
    for m in range(2*k*L+1,10000):
        b=seek(m)
        if a and b:
            return [(*a,-1),(*b,1)]
        a=b
    raise ValueError('no moduli')

def direct_check():
    total=0
    for k,L in ((2,4),(3,3),(4,3),(5,2)):
        for elementary in (True,False):
            pr=projection(k,L,elementary)
            for a,b in product(range(1-k*L,k*L), repeat=2):
                value=sum(sign*sum(w.get((r*a+j*b)%m,0) for j in range(m))
                          for m,r,w,sign in pr)
                assert value==int(a==b==0)
                total+=1
    print('O |',total,'direct tests of the two-modulus and four-modulus identities.')

def lifted(k,N,t,L,elementary):
    # All alphabet tuples at once. Produce actual signed product terms
    # by solving each residue test on its *local* projected letters.
    assert N<=L*L
    counter=Counter()
    tot=0
    for e in range(k):
        low=t%L+e*L
        high=t//L-e
        if not (0<=high<=k*(L-1) and low<=k*(L-1)):continue
        for m,r,w,sgn in projection(k,L,elementary):
            for j in range(m):
                fibers={}
                for x in range(N):
                    fibers.setdefault((r*(x%L)+j*(x//L))%m,[]).append(x)
                for cells in product(fibers,repeat=k):
                    c=sgn*w.get((sum(cells)-r*low-j*high)%m,0)
                    if not c:continue
                    assert abs(c)==1
                    tot+=1
                    for x in product(*(fibers[y] for y in cells)):counter[x]+=c
    for x in product(range(N),repeat=k):
        assert counter[x]==int(sum(x)==t)
    return tot

def signs():
    ns=0
    for k,N,L in ((2,10,4),(3,5,3),(4,3,2)):
        for t in range(k*(N-1)+1):
            for e in (False,True):
                ns+=lifted(k,N,t,L,e)
    print('O |',ns,'signed separated products tested at all carry targets on three alphabets.')

def minimum_cover():
    # One arbitrary nonnegative image yields a set of distinct cells.
    # Missing leaf assignments can always be filled and unused edges deleted.
    edges=[(x,(x+i)%4) for x in range(4) for i in (0,1)]
    rows=[(m,i,j) for m,i,j in product(range(2),repeat=3)]
    full=frozenset(rows)
    cases=Counter()
    choices=list(product(range(4),repeat=4))
    assert len(choices)==256
    first=set()
    for A in choices:
        for B in choices:
            got=frozenset((A[x]//2,A[x]%2,B[y]%2) for x,y in edges if A[x]//2==B[y]//2)
            cases[len(got)]+=1
            if len(got)>=4:first.add(got)
    assert sum(cases.values())==65536
    assert max(cases)<8 and any(full-u<=v for u in first for v in first)
    print('P | One-copy row maximum',max(cases),'over',sum(cases.values()),'maps. Two nonnegative copies suffice.')
    for a,b,c in product((0,1),repeat=3):
        assert -(a*b*c)==1-a+a*(1-b)+a*b*(1-c)-1
    print('P | Entrywise reduction to one negative product checked.')

if __name__=='__main__':
    residues()
    direct_check()
    signs()
    minimum_cover()
    print('All signed integer checks passed.')
