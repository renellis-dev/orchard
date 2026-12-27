"""Verify the W-prime-2 certificate directly, using exact integer sums.
No optimizer or external package is needed.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from bounds import log2,root

def sign(i,j):
    # Nine positions in a 3 by 3 grid, plus position 9.
    assert i!=j
    return 1 if 9 in (i,j) or i//3==j//3 or i%3==j%3 else -1

def score(x):
    s=[1-2*((x>>j)&1) for j in range(10)]
    return sum(sign(i,j)*s[i]*s[j] for i in range(10) for j in range(i))

def certificate():
    lev=(-15,-9,-7,-1,1,7,9,15)
    val=(264,0,0,0,103,223,234,442)
    counts=(12,140,180,180,180,180,140,12)
    w=dict(zip(lev,val))
    levels=[score(x) for x in range(1<<10)]
    assert Counter(levels)==dict(zip(lev,counts))
    p=[w[l] for l in levels]; q=[w[-l] for l in levels]
    assert sum(p)==sum(q)==99912 and sum(i*i for i in p)==sum(i*i for i in q)
    assert sum(i*i for i in p)*2**8 < 99912**2
    return p,q

def collision(p,q):
    # A base-three signed difference is unique since the digits lie in
    # {-1,0,1}. Adding the common offset gives ordinary ternary notation.
    n=len(p).bit_length()-1
    assert len(p)==len(q)==2**n
    ids=[sum(((i>>j)&1)*3**j for j in range(n)) for i in range(2**n)]
    center=(3**n-1)//2
    out=[0]*3**n
    for i,u in enumerate(p):
        if u:
            shift=center+ids[i]
            for j,v in enumerate(q):
                if v:out[shift-ids[j]]+=u*v
    assert sum(out)==sum(p)*sum(q)
    value=sum(z*z for z in out)
    # Independent implementation with a disjoint pair of masks instead
    # of the ternary index, also checking the zero and sign conventions.
    A=[(i,w) for i,w in enumerate(p) if w]
    B=[(i,w) for i,w in enumerate(q) if w]
    d=Counter()
    for i,u in A:
        for j,v in B:
            d[i & ~j, j & ~i]+=u*v
    assert d[0,0]==out[center] and sum(w*w for w in d.values())==value
    assert sorted(d.values())==sorted(z for z in out if z)
    return value

def check_tensor():
    base={(i,j,k,l):int(i==k and j==l)+int(i==l and j==k)
          for i,j,k,l in product(range(2),repeat=4)}
    # Order is (a,a',b,b'). Flip the second reader at each diagonal.
    w={e:base[e[0],1-e[1],e[2],1-e[3]] for e in base}
    assert {e for e in w if w[e] and (e[0]!=e[1] or e[2]!=e[3])}=={(0,1,0,1),(1,0,1,0)}
    for (i,j,k,l),c in w.items():
        assert bool(c)==(i-k==j-l)
        assert c==int(i==j and k==l)+2*int(i!=j and i-k==j-l)
    # A finite instance with errors: positions retaining the diagonal plus
    # every collision are enumerated directly, including multiplicities.
    A=[0,1,2,4,7,8,12,15]
    B=[0,3,5,6,10,11,15]
    def bit(v,r):return (v>>r)&1
    cnt=0
    for i,j,k,l in product(A,A,B,B):
        v=1
        for r in range(4):v*=w[bit(i,r),bit(j,r),bit(k,r),bit(l,r)]
        if v and (i!=j or k!=l): cnt+=1
    d=Counter((i&~k,k&~i) for i,k in product(A,B))
    assert cnt==sum(a*(a-1) for a in d.values())>0
    print('F  four-copy restricted error count',cnt,'out of',len(A)**2*len(B)**2)


def rhombus():
    """F.8. Replace each concave entropy by a global affine majorant."""
    t=Q('0.81475842')
    d=Q('0.295142051435')
    R=root(2+2*t*t)
    a=2*root(2)*t
    b=2*R-a
    den=a+R-1-t
    assert a.a>0 and b.a>0 and den.a>0
    def ce(x,d):
        return -x*log2(d)-(1-x)*log2(1-d)
    def line(x):
        return 2*(a*(2+x-ce(x,d))+b*(1-ce((1-x)/2,(1-d)/2)))/den
    for x in [Q(0),Q(1),d]:
        w=line(x)
        w.inside('2.90225569288','2.90225569290')
        print('F.8 affine lower bound at',x,w.show(18))
    for k in range(1,7):
        # Independently enumerate the six local symbols. Each type count
        # and the size of each adjacent-pair projection is checked.
        from math import factorial,comb
        six=[s for s in product([0,1],repeat=4) if s[0]-s[2]==s[1]-s[3]]
        count=Counter()
        proj={}
        for rows in product(six,repeat=k):
            dif=sum(x!=xp for x,xp,y,yp in rows)
            if not dif: continue
            gam=sum(x!=y for x,xp,y,yp in rows)
            bet=sum(x==yp for x,xp,y,yp in rows)
            assert dif+gam+bet==k
            key=(dif,gam,bet)
            count[key]+=1
            v=proj.setdefault(key,[set() for _ in range(4)])
            word=[sum(q<<j for j,q in enumerate(word)) for word in zip(*rows)]
            x,xp,y,yp=word
            assert (x^y).bit_count()==(xp^yp).bit_count()==gam
            assert (x^yp).bit_count()==(xp^y).bit_count()==k-bet
            for arr,pair in zip(v,[(x,y),(xp,yp),(x,yp),(xp,y)]):
                arr.add(pair)
        assert sum(count.values())==6**k-4**k
        for (dif,gam,bet),cnt in count.items():
            assert cnt==2**k*factorial(k)//(factorial(dif)*factorial(gam)*factorial(bet))
            assert [len(p) for p in proj[dif,gam,bet]]==[
                2**k*comb(k,r) for r in (gam,gam,bet,bet)]
        print('F.8 length',k,'types',len(count),'nontrivial entries',sum(count.values()))


def all_angles():
    """F.9: intervals for the angular inequality after completing the square.
    Positive and negative q give the same coefficients, except for one
    sign in the mixed term. The proof is uniform in both signs.
    """
    from bounds import IV,iv,h,LN2
    def sqrt_iv(z):
        z=iv(z)
        return IV(root(z.a).a,root(z.b).b)
    def short(z):
        # Keep exact outward endpoints even for a large rational logarithm.
        a=10**25
        return IV(Q((z.a*a)//1,a),Q(-((-z.b*a)//1),a))
    t=Q('0.81475842')
    d0=Q('0.295142051435')
    r=Q('1.451127846441')
    f0=(1-d0)/2
    assert (h(Q(1,5))+Q(4,5)).b<3-r and Q(3,2)<3-r
    R0=root((1+t*t)/2)
    beta=2*(1-t*t)/(1+t*t)
    p=root(2)*t
    n2=short(LN2)
    z0=short(r-2+h(d0)-d0)
    u0=short(1-h(f0))
    ell=short(log2((1-f0)/f0))
    m=short(log2(d0/f0))
    c0=r*(1+t)-2*p*z0-2*r*R0+2*(2*R0-p)*u0
    l0=-4*p*m-2*ell*(2*R0-p)
    print('F.9 intercept',c0.show(17),'slope',l0.show(17))
    c0.inside('0.000000000005','0.00000000002')
    l0.inside('-0.000000001','0.000000001')
    assert Q(71,100)**2>Q(1,2)
    # [0,0.71] contains the interval [0,1/sqrt(2)].
    N=142
    cert=[]
    for i in range(N):
        q=IV(Q(i,200),Q(i+1,200))
        w=sqrt_iv(1-q*q)
        wt=beta*q*w
        total=R0*(sqrt_iv(1+wt)+sqrt_iv(1-wt))
        J=2*R0*R0*beta*beta*w*w/((1+sqrt_iv(1-wt*wt))*(2*R0+total))
        K=total-p*w
        D=p+2*R0*R0*beta*w/total
        a=2*p*(z0+u0)/(1+w)+(r-2*u0)*J
        e=4*p*m/(1+w)-2*ell*(p/(1+w)-J)
        xx=(16*p*w+4*K)/n2
        yy=(5*p*w+4*K)/n2
        c=4*D/n2
        X=xx-q*q*c*c/yy
        A=a-ell*ell*D*D/yy
        E=e+2*ell*D*c/yy
        cert.append((yy.a,X.a,A.a,max(E.b,-E.a)))
    print('F.9 angular intervals',N,'coarse enclosures',
          [round(float(op(col)),7) for op,col in zip((min,min,min,max),zip(*cert))])
    for y,x,a,e in cert:
        assert y>11 and x>20 and a>Q(1,100) and e<Q(1,2)

def run():
    if not __debug__: raise RuntimeError('Run without -O')
    check_tensor()
    rhombus()
    all_angles()
    assert collision([1,1],[1,1])==6
    assert collision([2,1,1,2],[1,2,2,1])==180
    assert 2*log2(Q(8,3)).a>root(8).b
    p,q=certificate()
    z=collision(p,q)
    assert z==4954055658254640
    bound=log2(Q(99912**4,z))/5
    bound.inside('2.85918997498','2.85918997500')
    assert (99912**4)**1000>z**1000*2**14295
    print('F  uniform bound',(2*log2(Q(8,3))).show())
    print('F  two-bit bound',log2(Q(36,5)).show())
    print('F  ten-bit mass',sum(p),'word support',sum(x>0 for x in p),
          'collision numerator',z)
    print('F  ten-bit lower-bound constant',bound.show())
    print('All collision certificates passed.')
if __name__=='__main__':
    run()
