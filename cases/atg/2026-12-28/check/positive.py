"""Exact interval test for nonnegative maps on the eight-cycle.
Endpoints of I are integers in units 2^-BITS. Only rational and
integer arithmetic is used. The optimizer does not enter the proof.
"""
from math import isqrt
from functools import lru_cache
from fractions import Fraction as Q
from collections import Counter
from bounds import log2

BITS=82
D=1<<BITS
P=19
T=916813
t=Q(T,1<<P)
assert 1<t<2 and T%2==1
TILT=D*T//(1<<P)

@lru_cache(maxsize=40000)
def fracpow(x):
    """Both bounds on x^(t-1), in fixed-point units."""
    assert x>=0
    l=h=x
    low=high=D
    for i in reversed(range(P)):
        l=isqrt(l*D)
        w=h*D
        h=isqrt(w)
        h+=int(h*h<w)
        if (T>>i)&1:
            low=low*l//D
            high=(high*h+D-1)//D
    return low,high

class I:
    __slots__=('l','h')
    def __init__(self,l,h=None):
        self.l=l
        self.h=h if h is not None else l
        assert self.l<=self.h
    def mid(self):return (self.l+self.h)//2
    def width(self):return self.h-self.l
    def contains0(self):return self.l<=0<=self.h
    def neg(self):return I(-self.h,-self.l)
    def __neg__(self):return self.neg()
    def __add__(self,b):return I(self.l+b.l,self.h+b.h)
    def __sub__(self,b):return I(self.l-b.h,self.h-b.l)
    def __mul__(self,b):
        z=(self.l*b.l,self.l*b.h,self.h*b.l,self.h*b.h)
        return I(min(z)//D,(max(z)+D-1)//D)
    def scale(self,k):
        return I(self.l*k,self.h*k) if k>=0 else I(self.h*k,self.l*k)
    def shift(self,d):
        return I(self.l+d,self.h+d)
    def posdiv(self,b):
        assert b.l>0
        return I(self.l*D//(b.h if self.l>=0 else b.l),
                 -((-self.h*D)//(b.l if self.h>=0 else b.h)))
    def fp(self):
        return I(fracpow(self.l)[0],fracpow(self.h)[1])
    def power(self):
        return self*self.fp()

ONE=I(D)
ZERO=I(0)
def plus(q):return q[0]+q[1]+q[2]+q[3]
def around(x):return [x[i-1]+x[i] for i in range(4)]

def calc(a,b,grad=False):
    u=[a,b,ONE-a,ONE-b]
    dx=[z.fp() for z in u]
    x=[dx[i]*u[i] for i in range(4)]
    w=around(x)
    dy=[z.fp() for z in w]
    y=[dy[i]*w[i] for i in range(4)]
    z=plus(y)
    F=(y[0]+y[1]-a*z,y[1]+y[2]-b*z)
    if not grad:return F
    def deriv(i):
        e=[ZERO]*4
        e[i]=dx[i]*I(TILT)
        e[i+2]=-dx[i+2]*I(TILT)
        f=[r*s*I(TILT) for r,s in zip(around(e),dy)]
        return (f[0]+f[1]-a*plus(f)-(z if i==0 else ZERO),
                f[1]+f[2]-b*plus(f)-(z if i==1 else ZERO))
    c,e=deriv(0)
    d,f=deriv(1)
    return F,(c,d,e,f),plus([v*w0 for v,w0 in zip(y,w)]),plus([v*w0 for v,w0 in zip(x,u)])

def reduce_box(a,b):
    # Use the interval Jacobian on line segments to the midpoint.
    F,J,_,_=calc(a,b,True)
    if any(not f.contains0() for f in F):return False,'raw'
    x=I(a.mid());y=I(b.mid());fa,fb=calc(x,y)
    u,v,w,z=J
    da,db=a-x,b-y
    if not (fa+u*da+v*db).contains0() or not (fb+w*da+z*db).contains0():
        return False,'mean'
    # Premultiply by the adjugate of the scaled Jacobian midpoint.
    c,d,e,f=[q.mid() for q in J]
    def row(alpha,beta,r,s,p,q,X,Y):
        A=r.scale(alpha)+s.scale(beta)
        B=p.scale(alpha)+q.scale(beta)
        C=fa.scale(alpha)+fb.scale(beta)
        # 0 is in A*X+B*Y+C. Intersect X with (-B*Y-C)/A if possible.
        R=-(B*Y+C)
        if not (A*X-R).contains0():return None
        if A.contains0():return X
        if A.h<0:R,A=-R,-A
        L=R.posdiv(A)
        lo=max(L.l,X.l);hi=min(L.h,X.h)
        return None if lo>hi else I(lo,hi)
    na=row(f,-d,u,w,v,z,da,db)
    if na is None:return False,'first'
    nb=row(-e,c,v,z,u,w,db,na)
    if nb is None:return False,'second'
    return [na+x,nb+y],'go'

def rate_bound(a,b):
    _,_,num,base=calc(a,b,True)
    val=num.posdiv(base.power())
    return (1-log2(Q(val.h,D))/2)/t

def run():
    boxes=[(I(D//2,D),I(D//2,D))]
    counts=Counter()
    roots=[]
    goal=Q('0.16959789477250')
    while boxes:
        a,b=boxes.pop()
        if b.l>a.h:
            counts['symmetry']+=1;continue
        a=I(max(a.l,b.l),a.h)
        b=I(b.l,min(b.h,a.h))
        got,code=reduce_box(a,b)
        counts[code]+=1
        if not got:continue
        old=max(a.width(),b.width())
        a,b=got
        if max(a.width(),b.width()) < D>>43:
            price=rate_bound(a,b)
            if price.a>goal:
                roots.append((a,b,price))
                continue
        if max(a.width(),b.width())*3 <= old*2:
            boxes.append((a,b))
        elif a.width()>=b.width():
            assert a.width()>1
            boxes.extend([(I(a.l,a.mid()),b),(I(a.mid(),a.h),b)])
        else:
            assert b.width()>1
            boxes.extend([(a,I(b.l,b.mid())),(a,I(b.mid(),b.h))])
        assert sum(counts.values())<400000
    assert sum(counts.values())==2649 and len(roots)==4
    print('P |',sum(counts.values()),'boxes and',len(roots),'remaining rectangles.')
    checks=['0.2140703','0.1696028','0.16959789477250','0.1696028']
    for (a,b,price),cut in zip(sorted(roots,key=lambda r:r[0].mid()),checks):
        assert price.a>Q(cut)
        print('P | Grid rectangle',a.l,a.h,b.l,b.h,price.show(15))

def upper():
    masses=[24490247487306,40654380753861,24490247487306,4878817989305,
            279529645814,48429001289,279529645814,4878817989305]
    d=10**14
    def entropy(z):
        assert sum(z)==d and min(z)>0
        return -sum(Q(q,d)*log2(Q(q,d)) for q in z)
    xy=entropy(masses)
    marginal=lambda j:entropy([masses[i]+masses[i+j] for i in range(0,8,2)])
    hm=(marginal(-1)+marginal(1))/2
    assert xy.a>2 and hm.b<Q('1.16959789477258')
    print('P | Rational law joint H',xy.show(18),'mean marginal H',hm.show(18))

if __name__=='__main__':
    run()
    upper()
    print('All positive-map checks passed.')
