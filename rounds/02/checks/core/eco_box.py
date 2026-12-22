"""Outward integer intervals for nonnegative data, signed basic operations, positive divisors.
No binary floating-point comparison is used to accept or reject a certificate.
"""
from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
B=10**24
def ceil(n,d):return -((-n)//d)
def floor_root(a,n):
 assert n>=1 and a>=0
 if n==1:return a
 if n==2:return isqrt(a)
 if a<=1:return a
 x=1<<ceil(a.bit_length(),n)
 while True:
  nextx=((n-1)*x + a//(x**(n-1)))//n
  if nextx>=x:break
  x=nextx
 assert x**n<=a<(x+1)**n
 return x
def box(a,b):
 assert isinstance(a,int) and isinstance(b,int) and a<=b
 out=object.__new__(I);out.lo=a;out.hi=b
 return out
def z(t):
 if isinstance(t,I):return t
 if isinstance(t,int):return box(t*B,t*B)
 assert isinstance(t,(str,F))
 x=F(t)*B
 return box(x.numerator//x.denominator,ceil(x.numerator,x.denominator))
def bounds(p,q):return box(z(p).lo,z(q).hi)
def wid(s):
 if '/' in s:return F(0)
 return F(1,2*10**(len(s.split('.')[1])if '.'in s else 0))
def accepts(x,s,u=1):
 x=z(x);g=F(s);h=wid(s)
 if x.lo*u>=(g-h)*B and x.hi*u<=(g+h)*B:return True
 assert x.hi*u<(g-h)*B or x.lo*u>(g+h)*B,('round-off inconclusive',x,s)
 return False
class I:
 __slots__=('lo','hi')
 def __add__(x,y):
  y=z(y);return box(x.lo+y.lo,x.hi+y.hi)
 __radd__=__add__
 def __neg__(x):return box(-x.hi,-x.lo)
 def __sub__(x,y):return x+-z(y)
 def __rsub__(x,y):return z(y)+-x
 def __mul__(x,y):
  y=z(y)
  if x.lo>=0 and y.lo>=0:return box(x.lo*y.lo//B,ceil(x.hi*y.hi,B))
  t=[a*b for a in (x.lo,x.hi)for b in (y.lo,y.hi)]
  return box(min(t)//B,ceil(max(t),B))
 __rmul__=__mul__
 def __truediv__(x,y):
  y=z(y);assert y.lo>0
  return box(x.lo*B//(y.hi if x.lo>=0 else y.lo),ceil(x.hi*B,y.lo if x.hi>=0 else y.hi))
 def __rtruediv__(x,y):return z(y)/x
 def __pow__(x,n):
  assert isinstance(n,int)and n>=0
  if not n:return z(1)
  if n==1:return x
  t=x**(n//2)
  return (t*t)*x if n%2 else t*t
 def root(x,n=2):
  assert x.lo>=0,x
  lo=x.lo*B**(n-1);hi=x.hi*B**(n-1)
  a=floor_root(lo,n);b=floor_root(hi,n)
  return box(a,b+int(b**n<hi))
 def __abs__(x):
  if x.lo>=0:return x
  if x.hi<=0:return -x
  return box(0,max(-x.lo,x.hi))
 def mid(x):return (x.lo+x.hi)/(2*B)
 def cert(x):return [x.lo,x.hi]
 def __hash__(x):return hash((x.lo,x.hi))
 def __eq__(x,y):return isinstance(y,I)and x.lo==y.lo and x.hi==y.hi
 def __repr__(x):return '[%.13g, %.13g]'%(x.lo/B,x.hi/B)
def gm(xs):
 xs=list(xs)
 return z(prod(xs)).root(len(xs))
def dot(v,w):
 assert len(v)==len(w)
 return sum(a*b for a,b in zip(v,w))
def dist(x,y):return abs(z(x)-z(y))
def rvec(x):return [round(t.mid(),11)for t in x]
def certified(x):return [t.cert()for t in x]
def normalize(x):return [v/sum(x)for v in x]
def trans(x):return list(zip(*x,strict=True))
