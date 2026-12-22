"""Cohen kappa envelopes. Counts, not individual probabilities. Empty classes allowed.

One square table, same classes on both axes, unweighted. No validation of the
sampling design. All exact comparisons use Fraction or unbounded integers.
"""
from fractions import Fraction as F
import itertools, math
if not __debug__:raise RuntimeError('Enable assertions')
def chance_bounds(K,p):
    p=F(p)
    assert K>=2 and 0<=p<=1
    delta=1-p
    lo=F(1,K)-delta**2/2 if K*delta<=2 else p*p/(K-2)
    return lo,(1+p*p)/2
def kappa_bounds(K,p):
    p=F(p);lo,hi=chance_bounds(K,p)
    if p==1:return F(1),F(1)
    return (p-hi)/(1-hi),(p-lo)/(1-lo)
def box(K,p_lo,p_hi,k_lo,k_hi):
    """Feasibility for true proportions. Do not use this to infer one
    confusion matrix from means over several folds or several maps."""
    a=max(F(0),F(p_lo));b=min(F(1),F(p_hi));l=F(k_lo);h=F(k_hi)
    if a>b or l>h:return False
    if a==1:return l<=1<=h
    lower=kappa_bounds(K,a)[0];upper=kappa_bounds(K,b)[1]
    return max(l,lower)<=min(h,upper)
def cell(token,scale=1):
    """Closed half-unit rounding interval. Supply a decimal as printed."""
    assert isinstance(token,str)
    s=token.strip()
    if s.endswith('%'):s=s[:-1];scale=100
    d=len(s.partition('.')[2])
    x=F(s)/scale;eps=F(1,2*scale*10**d)
    return x-eps,x+eps
def calc(A):
    k=len(A);assert k>=2
    assert all(len(row)==k and all(v>=0 for v in row)for row in A)
    row=[sum(rr)for rr in A];col=list(map(sum,zip(*A)))
    n=sum(row);d=sum(A[i][i]for i in range(k))
    score=sum(x*y for x,y in zip(row,col))
    assert n>0
    return n,d,score,F(d,n),F(n*d-score,n*n-score) if n*n!=score else None
def witness(K,p,which):
    """Extremizers for real proportions p. Return Fraction entries."""
    p=F(p)
    assert 0<=p<=1 and K>=2
    e=1-p
    A=[[F(0)]*K for _ in range(K)]
    if p==1:
        A[0][0]=A[1][1]=F(1,2)
    elif which=='lower':
        A[0][0]=p;A[0][1]=A[1][0]=e/2
    else:
        assert which=='upper'
        y=max(0,F(1,K)-e/2)
        A[0][0]=A[1][1]=y
        for i in range(2,K):A[i][i]=(p-2*y)/(K-2)
        A[0][1]=e
    z=calc(A)
    assert z[0]==1 and z[3]==p and z[-1]==kappa_bounds(K,p)[which=='upper']
    return A
def distribute(K,D,E):
    """D smallest discrete increments of y^2 and y^2+E*y, with ties."""
    assert K>=2 and min(D,E)>=0
    if D==0:return [0]*K
    def count(t,penalty):return max(0,(t-penalty+1)//2)
    low,high=0,E+2*D
    while high>low+1:
        t=(low+high)//2
        if 2*count(t,E)+(K-2)*count(t,0)>=D:high=t
        else:low=t
    v=[]
    for i in range(K):
        v.append(count(low,E if i<2 else 0))
    need=D-sum(v)
    for i,u in enumerate(v):
        if need and 2*u+1+(E if i<2 else 0)==high:
            v[i]+=1;need-=1
    assert sum(v)==D and max(v[:2])<=min(v[2:],default=D)+1
    return v
def int_dots(K,N,D):
    """Sharp endpoints of sum(row_i*column_i) for integer tables. D<N."""
    assert K>=2 and 0<=D<N
    E=N-D
    v=distribute(K,D,E)
    return sum(z*z for z in v)+E*(v[0]+v[1]),(N*N+D*D)//2
def integer_witness(K,N,D,which):
    E=N-D;lo,hi=int_dots(K,N,D)
    A=[[0]*K for _ in range(K)]
    if which=='upper':
        for i,z in enumerate(distribute(K,D,E)):A[i][i]=z
        A[0][1]=E
        target=lo
    else:
        assert which=='lower'
        A[0][0]=D;A[0][1]=E//2;A[1][0]=E-E//2
        target=hi
    assert calc(A)[:3]==(N,D,target)
    return A
def int_bounds(K,N,D):
    if D==N:
        if N<2:raise ValueError('undefined')
        return F(1),F(1)
    lo,hi=int_dots(K,N,D)
    return F(N*D-hi,N*N-hi),F(N*D-lo,N*N-lo)
def possible_counts(K,N,p_lo,p_hi,k_lo,k_hi):
    """Necessary test, may leave holes. Output inclusive integer intervals
    for S after exact inversion of kappa. N>=1."""
    assert N>=1 and K>=2
    l,h=F(k_lo),F(k_hi)
    if l>h:return
    for D in range(max(0,math.ceil(F(p_lo)*N)),min(N,math.floor(F(p_hi)*N))+1):
        if D==N:
            if N>=2 and l<=1<=h:yield D,None,None
        elif l<1:
            a,b=int_dots(K,N,D)
            if h<1:a=max(a,math.ceil((N*D-h*N*N)/(1-h)))
            b=min(b,math.floor((N*D-l*N*N)/(1-l)))
            if a<=b:yield D,a,b
