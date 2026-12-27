"""Rational interval certificates.  Run with plain Python 3.10+ (no packages)."""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction as Q
from math import isqrt

@dataclass(frozen=True)
class IV:
    a: Q
    b: Q
    def __post_init__(self):
        assert isinstance(self.a, Q) and isinstance(self.b, Q) and self.a <= self.b
    def __neg__(self):
        return IV(-self.b, -self.a)
    def __add__(self, other):
        z = iv(other)
        return IV(self.a + z.a, self.b + z.b)
    __radd__ = __add__
    def __sub__(self, other):
        return self + (-iv(other))
    def __rsub__(self, other):
        return (-self) + other
    def __mul__(self, other):
        z = iv(other)
        ends = (self.a*z.a, self.a*z.b, self.b*z.a, self.b*z.b)
        return IV(min(ends), max(ends))
    __rmul__ = __mul__
    def __truediv__(self, other):
        z = iv(other)
        assert z.a*z.b > 0
        return self * IV(1/z.b, 1/z.a)
    def inside(self, lo, hi):
        assert Q(lo) < self.a <= self.b < Q(hi), (lo, hi, float(self.a), float(self.b))
    def show(self, digits=17):
        def fmt(i):
            s = str(abs(i)).zfill(digits+1)
            return ('-' if i < 0 else '') + s[:-digits]+'.'+s[-digits:]
        return '['+fmt(self.a*10**digits//1)+', '+fmt(-((-self.b)*10**digits//1))+']'

def iv(x):
    if isinstance(x, IV): return x
    assert type(x) in (int, str, Q)
    return IV(Q(x), Q(x))

def root(x: Q | int, digits=39):
    q = Q(x)
    assert q >= 0
    m = 10**digits
    k = isqrt((q.numerator*m*m)//q.denominator)
    assert Q(k*k, m*m) <= q < Q((k+1)**2, m*m)
    return IV(Q(k,m), Q(k+1,m))

def ln_core(q: Q, n=43):
    # q in [1,2]. Bound the positive tail of 2*sum t^(2j+1)/(2j+1).
    assert 1 <= q <= 2
    t = (q-1)/(q+1)
    u = t*t
    term = t
    s = Q(0)
    for i in range(n):
        s += 2*term/(2*i+1)
        term *= u
    return IV(s, s+2*term/((2*n+1)*(1-u)))

LN2 = ln_core(Q(2))
def log2(x):
    q = Q(x)
    assert q > 0
    k = 0
    while q < 1: q *= 2; k -= 1
    while q > 2: q /= 2; k += 1
    return k+ln_core(q)/LN2

def h(t):
    assert 0 < t < 1
    return -t*log2(t)-(1-t)*log2(1-t)
def z(t):
    return h(2*t)+2*t

def sparse_test():
    w = root(8)
    u = Q(1487,4000)
    lo = 2*(w-2)*h(u)+(4-w)*z(u)
    lo.inside('3.4107520874','3.4107520876')
    s = Q(2579659233,10**10)
    v = Q(3826725044,10**10)
    d = root((1-s)**2+s*s)-s
    base = 4*(s*z(v)+d*h(v))
    slope = 4*(2*s*log2((1-2*v)/v)+d*log2((1-v)/v))
    base.inside('3.6267203981','3.6267203982')
    slope.inside('-0.0000000002','0.0000000002')
    end0, end1 = base-slope*v, base+slope*(Q(1,2)-v)
    assert Q('3.41075208') < lo.a and max(end0.b,end1.b) < Q('3.62672040')
    print('C  lower evaluation', lo.show())
    print('C  upper evaluation', base.show())
    print('C  upper derivative', slope.show())
    print('C  tangent at 0,1/2', end0.show(),end1.show())
    print('C  elementary lower', (2*log2(3)).show())
    # The elementary preflat upper bound uses a monotone square root.
    r = log2(3)-1
    val = 2*(r+IV(root(2-r.b**2).a,root(2-r.a**2).b))
    assert val.b < 4
    print('C  preflat upper   ',val.show())

def w_test():
    # The exact identity q^2*1521 - p^2*1520 = 1521*(10x^2-38)^2
    # has the same leading and constant coefficients on each side.
    assert 1521*2*10*38-1520*39**2 == -1521*2*10*38
    assert Q(27,4) < Q(19,10)**3
    assert Q(19,10)**2 < Q(19,5) < 4
    p = lambda x: 39*x
    q = lambda x: 10*x*x+38
    a = Q(39,20)
    assert p(2) == q(2) == 78
    assert p(a)-q(a) == Q(1,40)
    assert p(a)/q(a) == Q(3042,3041)
    rate = log2(Q(1521,1520))/2
    rate.inside('0.00047441','0.00047442')
    print('A  exact rate 0.5 log2(1521/1520)',rate.show())
    print('A  ratio at 39/20',p(a)/q(a))
    assert Q(189,100)**3 > Q(27,4)
    for k in range(3,30):
        ck_pow = Q(k**k, (k-1)**(k-1))
        assert (ck_pow > Q(17,10)**k) == (k in (3,4))
        assert ck_pow < Q(189,100)**k
        A,B = (k-1)**(k-1),k**k
        P = lambda x: A*x**k*p(x)+B*q(x)
        R = lambda x: A*x**k*q(x)+B*p(x)
        for x in (Q(189,100), Q(19,10), Q(39,20), Q(2)):
            assert R(x)-P(x)==(A*x**k-B)*(10*x-19)*(x-2)
        assert P(Q(189,100)) < R(Q(189,100))
        assert P(Q(39,20)) > R(Q(39,20))
        assert P(2)==R(2)
        if k==4:
            assert P(2)==R(2)==53664
            assert R(Q(9,5))-P(Q(9,5))==Q('5.48704')
            assert R(Q(39,20))-P(Q(39,20))==Q('-3.35982921875')
        if k==3:
            assert P(2)==4602
            print('A  equal endpoint example, k=3, rank',P(2),'gaps',
                  R(Q(189,100))-P(Q(189,100)),P(Q(39,20))-R(Q(39,20)))

def geometric_constants():
    assert 34*54 == 1836 and 2*1836 == 3672 and 1836+54 == 1890
    assert 3672 < 10000
    assert Q(3672,100)+3 <= 40
    assert (root(1836)+40).b < 100
    assert (root(512*1890)+root(1836)+40).b < 1100
    # Exact check of the equal-variance weights and of their rescaling.
    A,B = Q(13,10),Q(7,10)
    for i in range(-30,31):
        for j in range(-30+abs(i),31-abs(i)):
            x,y = Q(i,30),Q(j,30)
            a = (1+x*x-y*y)/2
            w = ((a+x)/2,(1-a+y)/2,(a-x)/2,(1-a-y)/2)
            assert min(w) >= 0 and sum(w)==1
            assert (w[0]-w[2],w[1]-w[3])==(x,y)
            vx = w[0]+w[2]-x*x
            vy = w[1]+w[3]-y*y
            assert vx==vy==(1-x*x-y*y)/2
            assert A*A*vx+B*B*vy==(A*A+B*B)/2*(vx+vy)
    print('B  constants and 1861 points in the diamond OK')

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O')
    sparse_test()
    w_test()
    geometric_constants()
    print('All rational interval and constant checks passed.')
