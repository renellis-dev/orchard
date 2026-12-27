"""Exact finite checks for M. None imports a numerical optimizer."""
from fractions import Fraction as Q
from collections import Counter
from itertools import product, combinations
from functools import lru_cache
from math import comb
from bounds import h

def compare_roots():
    # Verify a sign change first, then use monotonicity on [1/3,1/2].
    a,b=Q('0.47384092946805'),Q('0.47384092946807')
    f=lambda x:h(x)-h((1-x)/2)-Q(1,6)
    assert f(a).b<0<f(b).a
    for u in a,b:
        (6-6*h(u)).inside('0.01185219256','0.01185219257')
    x,y=Q('0.47346228033435'),Q('0.47346228033437')
    g=lambda z:5*h(z)-6*h((1-z)/2)
    assert g(x).b<0<g(y).a
    for u in x,y:
        (h(u)/6).inside('0.16632783454','0.16632783455')
    assert 5*h(Q(1,4)).a>4
    print('M.8 | Copy cost and production rate enclosed at different entropy crossings.')

@lru_cache(None)
def interpolation(degree,position):
    # Actual rational combination of evaluation maps at 0,...,degree.
    assert 0<=position<=degree
    nodes=list(range(degree+1))
    coeff=[]
    for i in nodes:
        p=[1]
        den=1
        for j in nodes:
            if i==j:continue
            p=[-j*p[0]]+[p[k-1]-j*p[k] for k in range(1,len(p))]+[p[-1]]
            den*=i-j
        coeff.append(Q(p[position],den))
    value=[sum(ci*i**k for i,ci in enumerate(coeff)) for k in nodes]
    assert value==[int(k==position) for k in nodes]
    return tuple(value)

def combine(terms):
    # terms have the form (local exponent, lower endpoint, upper endpoint).
    m=sum(a for _,a,_ in terms)
    n=sum(b for _,_,b in terms)
    assert all(a<=k<=b for k,a,b in terms)
    return interpolation(n-m,-m)[sum(k for k,_,_ in terms)-m]

def lifted(B,r,l):
    q=B-1
    # Evaluate all positions including wrong equalities, retaining only the local tests.
    out=Counter()
    for row in product(range(B),repeat=1+r+l):
        u=row[0];v=row[1:1+r];g=row[1+r:]
        one=[((r-1)*v[0]-l*u,-l*q,(r-1)*q)]
        one+=[(-j,-q,0) for j in v[1:]]+[(j,0,q) for j in g]
        two=[(-l*u*u+2*(r-1)*u*v[0],-l*q*q,2*(r-1)*q*q)]
        two+=[(-2*u*j,-2*q*q,0) for j in v[1:]]+[(j*j,0,q*q) for j in g]
        three=[(-(r-1)*v[0]**2,-(r-1)*q*q,0)]+[(j*j,0,q*q) for j in v[1:]]
        z=combine(one)*combine(two)*combine(three)
        assert z==int(all(k==u for k in g) and len(set(v))==1)
        if z:out[(u,g,v)]=z
    assert len(out)==B*B
    return out

def cycle():
    # Coordinate order is center, first leaf, second leaf. Center word is (i,j).
    eight=[(x,(x+d)%4) for x in range(4) for d in (0,1)]
    assert len(eight)==8
    for i in (0,1):
        assert len({(e[i],e[1-i]%2) for e in eight})==8
    # Each of the two digits is actually copied via three interpolation operations.
    cg=lifted(2,2,1)
    values={u:[(g[0],a[0],a[1],z) for (h,g,a),z in cg.items() if h==u] for u in range(2)}
    mapping1={(e[0],e[1]%2):r for r,e in enumerate(eight)}
    mapping2={(e[1],e[0]%2):r for r,e in enumerate(eight)}
    output=Counter()
    for i,(a,b) in enumerate(eight):
        for g,c,u,t in values[a%2]:
            for f,d,v,s in values[b%2]:
                j=mapping1[a,f]
                k=mapping2[b,g]
                assert i==j==k
                output[((i//4,c,d,i%4),(j//4,u,j%4),(k//4,v,k%4))]+=s*t
    target=Counter(((m,u,v,h0),(m,u,h0),(m,v,h0))
                   for m,u,v,h0 in product(range(2),range(2),range(2),range(4)))
    assert output==target
    print('M.8.1 | The full 32-entry output includes the returned label of size 4.')
    for n in range(1,5):
        table={x:set(product(*[(v,(v+1)%4) for v in x])) for x in product(range(4),repeat=n)}
        # If 2**n rows have a common column, those rows must be all neighbors of it.
        for y in product(range(4),repeat=n):
            rows=list(product(*[(v,(v-1)%4) for v in y]))
            assert len(rows)==2**n
            assert set.intersection(*(table[x] for x in rows))=={y}
    print('M.8.1 | No square block of side 2^n in the first four powers.')

def copies():
    cases=0
    for B in (2,3):
        for r,l in product(range(1,4),repeat=2):
            lifted(B,r,l)
            cases+=B**(1+r+l)
    print('M.4 | Exact local coefficient extraction on',cases,'assignments.')

def bins():
    # Exhaust the indicated alphabets and all functions to binary bins.
    tables=assignments=0
    for shape in ((2,2,2),(2,3)):
        E=list(product(*(range(k) for k in shape)))
        for mask in range(1,1<<len(E)):
            T=[x for i,x in enumerate(E) if mask>>i&1]
            tables+=1
            for f in product(*(list(product(range(2),repeat=k)) for k in shape)):
                z=lambda x:tuple(a[t] for a,t in zip(f,x))
                classes=Counter((i,x[i],z(x)) for i in range(len(shape)) for x in T)
                for x in T:
                    rival=any(y!=x and z(x)==z(y) and any(a==b for a,b in zip(x,y)) for y in T)
                    decoded=all(classes[i,x[i],z(x)]==1 for i in range(len(shape)))
                    assert rival!=decoded
                assignments+=1
    print('M.5 |',tables,'tables,',assignments,'assignments of binary bins.')

def schedule():
    for u in range(1,6):
        for v in range(1,6):
            for n in [1,2,11,20,139,500,501,1003,2048,10000]:
                # C2 = v, delta = 1/u. Use exact floors and deliberately indivisible reserves.
                s=0;k=2**(2*v)+1;steps=0
                while s<n:
                    l=min(n-s,(2*v*u+s)//(2*v*u))
                    t=2**(v*l)
                    assert 1<=l and k>=t
                    w=(k+t-1)//t
                    assert k<=w*t<=2*k
                    k*=2**((l+u-1)//u)
                    steps+=1
                    s+=l
                assert s==n and k**u>=2**(n+2*v*u) and steps<=n
    print('M.6 | 250 finite schedules with full recovery under indivisible sizes.')

if __name__=='__main__':
    compare_roots()
    copies()
    cycle()
    bins()
    schedule()
    print('All broadcast checks passed.')
