"""Nested projections and the two one-sided tests of note J; exact fractions."""
from fractions import Fraction as Q
from itertools import product,combinations
from math import gcd,lcm
from finite import rank

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
def total(x,y):
    return tuple(a+b for a,b in zip(x,y))
def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))
def scale(s,x):
    return tuple(s*a for a in x)
def kron(x,y):
    return tuple(a*b for a in x for b in y)
def unit(i,n):
    return tuple(int(j==i) for j in range(n))
def split(v,alg):
    # At the first node remove (1,1,0) tensored with each basis of the second site.
    assert len(v)==6
    coef=v[:2] if alg=='integral' else tuple(Q(v[i]+v[i+2],2) for i in range(2))
    removed=kron((1,1,0),coef)
    return removed,diff(v,removed)
def nested():
    u=(1,1,0)
    t=total(kron((0,1,1),(0,1)),kron((0,0,1),(1,0)))
    e=kron(u,(1,0))
    runs=0
    for q in (2,3,5,7,31,257):
        v=total(e,scale(q,t))
        assert diff(scale(Q(1,q),v),scale(Q(1,q),e))==t
        assert gcd(*v)==1 and t[4]==1 and v[4]==q
        # Every integer combination of u tensored with a basic column and v
        # has index-4 coordinate divisible by q. The required t has 1.
        assert all(kron(u,unit(i,2))[4]==0 for i in (0,1))
        for l0,l1,z0,z1 in product(range(-2,3),repeat=4):
            p=total(kron(u,(l0,l1,z0,z1)),kron(t,(1,-1)))
            for alg in ('integral','real'):
                columns=[p[j::2] for j in (0,1)]
                pieces=[split(col,alg) for col in columns]
                us,ts=zip(*pieces)
                assert all(total(a,b)==v0 for (a,b),v0 in zip(pieces,columns))
                assert all(x[:2]==x[2:4] and x[4:]==(0,0) for x in us)
                assert ts[0]==split(t,alg)[1]==scale(Q(1,q),split(v,alg)[1])
                assert ts[1]==scale(-1,ts[0])
                if alg=='integral':
                    assert ts[0]==t and gcd(*ts[0])==1
                    assert all(Q(x).denominator==1 for col in us+ts for x in col)
                else:
                    assert ts[0]!=t and dot(ts[0],e)==0
                    assert all(dot(a,b)==0 for a,b in pieces)
                    assert dot(p,p)==sum(dot(x,x) for x in us+ts)
                runs+=1
    print('J  nested splittings',runs,'non-saturated indices checked 2, 3, 5, 7, 31, 257')

def row_test():
    # Local size four, n=1, one node, target all ones; c0=8, b=14.
    X=(1,)*4
    m=1<<8
    d=3*m+1
    z=(0,1,-1,1<<219)
    col=total(X,scale(m*d,z))
    P=scale(Q(d-1,d),col)
    Z=scale(1-d,z)
    L=scale(Q(1,d),X)
    assert max(map(abs,P))>1<<219
    assert lcm(*(x.denominator for x in P))==d
    assert X==total(total(P,scale(m,Z)),L)
    assert max(map(abs,L))<=Q(1,m)
    box=list(product(range(2),repeat=4))
    rows=[diff(x,y) for x,y in combinations(box,2) if dot(diff(x,y),col)%(d*m)==0]
    assert rank(rows)==3
    assert all(dot(v,X)==0 and Q(dot(v,P),m).denominator==1 for v in rows)
    assert any(dot(v,P) for v in rows)
    # A tiny rational rotation gives a four-coordinate unit vector with a huge
    # common denominator and norm-one coefficients.
    a=1<<175
    c,s=Q(a*a-1,a*a+1),Q(2*a,a*a+1)
    u=((c+s)/2,(c-s)/2,Q(1,2),Q(1,2))
    assert dot(u,u)==1
    P1=scale(2,u)
    A=max(map(abs,P1))
    assert A<2 and lcm(*(x.denominator for x in P1)) > (1<<340)
    assert max(map(abs,diff(X,P1)))<Q(1,m)
    delta=1/(A*(1<<14))
    rows1=[diff(x,y) for x,y in combinations(box,2)
           if dot(x,u)//delta==dot(y,u)//delta]
    assert rank(rows1)>=2 and any(dot(v,u)!=0 for v in rows1)
    assert all(abs(dot(v,u))<delta and dot(v,X)==0 for v in rows1)
    print('J  row spans',rank(rows),rank(rows1),'magnitude bits',
          max(abs(v.numerator)//v.denominator for v in P).bit_length(),
          'denominator bits',lcm(*(x.denominator for x in P1)).bit_length())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O')
    nested()
    row_test()
    print('All one-sided checks passed.')
