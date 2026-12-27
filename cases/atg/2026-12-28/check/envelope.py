"""Second certificate for P. Convex upper envelopes on a square.
No stationarity equations, no interval Jacobian, no fitted tolerances.
"""
from functools import lru_cache
from math import isqrt
from fractions import Fraction as Q
from collections import Counter
from bounds import log2

D=10**32
R=29338021
S=1<<24
G=2651583755865677560
DEN=10**18
LO=Q('0.16959789477250')
def up(a,b):
    return (a+b-1)//b

# Integer scale for each operation is D. Process the exponent backwards.
@lru_cache(maxsize=131072)
def powers(x):
    assert x>=0
    l=u=D
    for i in range(24):
        arg=x if (R>>i)&1 else D
        l=isqrt(l*arg)
        ue=u*arg
        u=isqrt(ue)
        if u*u<ue:u+=1
    return l,u

@lru_cache(maxsize=65536)
def pair(a):
    b=D-a
    l,h=powers(a)
    j,k=powers(b)
    # Lower bound on a^(t+1)+(1-a)^(t+1), upper on absolute slope /(t+1).
    assert a>=b>=0
    return ((a*a*l+b*b*j)//(D*D), up(a*h-b*j,D))

@lru_cache(maxsize=65536)
def nt(x):
    return up(x*x*powers(x)[1],D*D)

@lru_cache(maxsize=131072)
def numerator(a,b):
    x=[up(powers(z)[1]*z,D) for z in [a,b,D-a,D-b]]
    return sum(nt(x[i]+x[i-1]) for i in range(4))

def strict(a,b,h):
    # Single supporting plane to the denominator at (a,b).
    # Use a lower bound on its value, taking a positive slope lower
    # estimate at positive increments and upper estimate at negative.
    vals=[]
    dmin=0
    dmax=0
    for x in (a,b):
        v,y=pair(x)
        u=D-x
        z=(x*powers(x)[0]-u*powers(u)[1])//D
        dmin+=v
        dmax+=up(x*x*powers(x)[1]+u*u*powers(u)[1],D*D)
        vals.append((max(0,z),y))
    w=powers(dmin)[0]
    base=dmin*w//D
    # derivatives have coefficient t*(t+1)*D0^(t-1)
    scale_lo=R*(R+S)*w
    scale_hi=R*(R+S)*powers(dmax)[1]
    factors=[[h*lo*scale_lo//(S*S*D),up(h*hi*scale_hi,S*S*D)] for lo,hi in vals]
    # offsets above are in units D**2
    for i in (1,-1):
        for j in (1,-1):
            lhs=base*D+i*factors[0][int(i<0)]+j*factors[1][int(j<0)]
            if G*lhs<=DEN*D*numerator(a+i*h,b+j*h):
                return False
    return True

def run():
    y=Q(G,DEN)
    assert 1<Q(R,S)<2 and S==2**24
    assert ((1-log2(y)/2)/Q(R,S)).a>LO
    counts=Counter()
    cells=[(3*D//4,3*D//4,D//4,0)]
    area=0
    while cells:
        a,b,h,depth=cells.pop()
        assert 0<h and D//2<=a-h<=a+h<=D and D//2<=b-h<=b+h<=D
        if strict(a,b,h):
            counts[depth]+=1
            area+=4*h*h
        else:
            assert h%2==0 and depth<30,(depth,a,b,h)
            k=h//2
            cells.extend((a+i*k,b+j*k,k,depth+1) for i in (1,-1) for j in (1,-1))
    assert area==D*D//4
    print('P | Strict convex comparisons. Full square, leaves',sum(counts.values()),
          'maximum depth',max(counts))
    print('P | Rate exceeds',LO)
    print('All convex envelope checks passed.')
if __name__=='__main__':run()
