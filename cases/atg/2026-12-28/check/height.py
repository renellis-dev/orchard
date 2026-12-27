"""Check selectors, exact packing, and rounded real Fourier products (note I).
Floating point only proposes the rounded matrices. Acceptance is rational.
"""
from itertools import product, combinations
from fractions import Fraction as Q
from math import prod, pi
import cmath

def log_ceiling(x):
    assert isinstance(x,int) and x >= 1
    return (x-1).bit_length()

def dyheight(x):
    assert x.denominator & (x.denominator-1) == 0
    return max(x.denominator.bit_length()-1, log_ceiling(max(1,abs(x.__ceil__()),abs(x.__floor__()))))

def digits(x):
    x=Q(x)
    assert x.denominator & (x.denominator-1)==0
    a=abs(x.numerator)
    return {i-(x.denominator.bit_length()-1): (1 if x>0 else -1)
            for i in range(a.bit_length()) if a>>i&1}

def selector_check(k,S):
    return all(sum(t)!=(k-1)*s or len(set(t+(s,)))==1
               for t in product(S,repeat=k-1) for s in S)

def pack_diagonal(k,S,B,c):
    # Each intended term is a product of coordinate vectors.
    assert selector_check(k,S)
    axes=[tuple(Q(2)**(B*a*(1 if i<k-1 else 1-k)) for a in S) for i in range(k)]
    cnt=[0,0,0]
    for x in product(range(len(S)),repeat=k):
        e=prod(axes[i][x[i]] for i in range(k))
        if len(set(x))==1:assert e==1;cnt[1]+=1
        elif e>=1:assert (e/(1<<c)).denominator==1;cnt[2]+=1
        else:assert e<=Q(1,1<<c);cnt[0]+=1
    return axes,cnt

def check_fourier(images, c, target):
    # Scalar supply 1, power n=1. Every image is an outer product.
    k=len(images[0])
    shape=tuple(len(axis) for axis in images[0])
    J=len(images)
    H=max(dyheight(v) for term in images for axis in term for v in axis)
    M=J*(2*H+1)**k
    N=2*k*H+1
    R=c+2+log_ceiling(M)
    I=range(max(-R,-k*H),min(k*H+1,c))
    B0=(1<<c)*(2*H+1)
    count=(1<<(k-1))*N*J
    p=c+2+log_ceiling(count*k*(B0+1)**(k-1))
    blocks=[[[digits(x) for x in axis] for axis in im] for im in images]
    for term,raw in zip(blocks,images):
        for u,v in zip(term,raw):
            for d,x in zip(u,v):
                assert all(abs(r)<=H for r in d)
                assert sum(s*Q(2)**r for r,s in d.items())==x
    phase=lambda a:cmath.exp(2j*pi*(a%N)/N)
    packed=[]
    for a in range(N):
        lam=sum(2.0**r*phase(-a*r) for r in I)/N
        for term in blocks:
            mats=[[(lam if i==0 else 1)*sum(s*phase(a*r) for r,s in d.items()) for d in axis]
                  for i,axis in enumerate(term)]
            for size in range(0,k+1,2):
                for subset in combinations(range(k),size):
                    mats2=[]
                    for i,axis in enumerate(mats):
                        factor=(-1)**(size//2) if i==0 else 1
                        mats2.append(tuple(round(factor*(z.imag if i in subset else z.real)*(1<<p)) for z in axis))
                    packed.append(mats2)
    assert len(packed)==count
    assert all(abs(y)<=(B0+1)*(1<<p) for mat in packed for axis in mat for y in axis)
    tails=[0,0]; residual=Q(0)
    # All subsequent evaluations, including constructed factors, use integers/rationals only.
    for pos in product(*(range(s) for s in shape)):
        coef={}
        for term in blocks:
            for tup in product(*(row[v].items() for row,v in zip(term,pos))):
                r=sum(t[0] for t in tup)
                coef[r]=coef.get(r,0)+prod(t[1] for t in tup)
        assert all(abs(t)<=M for t in coef.values())
        lo,mid,hi=[sum((v*Q(2)**r for r,v in coef.items() if fn(r)),Q(0))
                   for fn in (lambda r:r < -R,lambda r:r in I,lambda r:r>=c)]
        assert abs(lo)<=Q(1,1<<(c+2)) and (hi/(1<<c)).denominator==1
        tails[0]+=bool(lo); tails[1]+=bool(hi)
        original=sum(prod(axis[v] for axis,v in zip(im,pos)) for im in images)
        assert lo+mid+hi==original
        recovered=Q(sum(prod(axis[v] for axis,v in zip(mat,pos)) for mat in packed),1<<(p*k))
        assert abs(recovered-mid)<=Q(1,1<<(c+2))
        old=target(pos)-original
        old_high=((old/(1<<(c+1))).__round__())*(1<<(c+1))
        assert abs(old-old_high)<=Q(1,1<<(c+1))
        new_high=old_high+hi
        new_low=target(pos)-recovered-new_high
        assert (new_high/(1<<c)).denominator==1 and abs(new_low)<=Q(1,1<<c)
        residual=max(residual,abs(new_low))
    assert min(tails)>0
    print('I  image count',J,'to',count,'input height',H,'grid bits',p,
          'discarded tails (low/high)',tails,'max final error',residual)
def run():
    assert not selector_check(3,(0,1,2))
    for k in range(2,7):
        # Equal-radius base-k words, with no base-k carries from k-1 summands.
        S=tuple(sum(k**i for i in A) for A in combinations(range(4),2))
        assert selector_check(k,S)
        axes,cnt=pack_diagonal(k,S,4,3)
        assert cnt[1]==len(S) and min(cnt)>0
    axes,cnt=pack_diagonal(3,(0,1,3,4),6,3)
    assert cnt==[30,4,30]
    check_fourier([axes],2,lambda x:int(len(set(x))==1))
    # Add a signed dyadic term with two tails in every single entry.
    # Each perturbation 2^32-2^-32 shares the same site as its opposite error.
    signed=[(Q(2)**32-Q(2)**-32,)*4,(1,-1,1,-1),(1,)*4]
    check_fourier([axes,signed],2,lambda x:int(len(set(x))==1))
    print('All height-exchange checks passed.')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    run()
