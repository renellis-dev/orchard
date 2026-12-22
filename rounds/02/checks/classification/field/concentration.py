"""Sharp concentration certificate conditional on a reference composition.

Tables in this module: rows=true labels, columns=predictions, unlike L396.
Units may be counts, Fraction or probabilities. No rounding in decisions.
"""
from fractions import Fraction as F
from bounds import calc, cell
from math import ceil, floor

def dot(a,b):
    assert len(a)==len(b)
    return sum(v*z for v,z in zip(a,b))

def tv(a,b):
    assert sum(a)==sum(b) and len(a)==len(b)
    return sum(abs(x-y)for x,y in zip(a,b))*F(1,2)

def steep(x,t):
    assert len(x)>=2 and 0<=t and min(x)>=0 and sorted(x,reverse=True)==list(x)
    z=list(x);left=min(sum(z)-z[0],t)
    z[0]+=left
    for i in range(len(z)-1,0,-1):
        d=min(z[i],left)
        z[i]-=d;left-=d
    assert sum(x)==sum(z) and left==0 and tv(z,x)<=t
    return z

def cap(x,t,e):
    """Upper bound on the count product given at most t reference edits,
    at most e errors in a new classification with arbitrary predictions."""
    x=sorted(x,reverse=True)
    return dot(steep(x,t),steep(x,t+e))

def extremal(x,t,e):
    x=sorted(x,reverse=True)
    a=steep(x,t)
    rows=send(a,[z-q for z,q in zip(a,steep(x,t+e))][1:])
    n,d,s,*_=calc(rows)
    assert tv(x,a)<=t and n-d==min(e,n-a[0]) and s==cap(x,t,e)
    return rows

def send(a,errors):
    """All errors go to the largest class. errors lists counts by true
    class starting at the second largest."""
    assert len(a)==len(errors)+1
    out=[[val*int(i==j) for j in range(len(a))]for i,val in enumerate(a)]
    for i,q in enumerate(errors,1):
        assert 0<=q<=a[i]
        out[i][0]=q;out[i][i]-=q
    return out

def required(p,k):
    """Minimum chance if p>=given oa and kappa<=given k, k<1."""
    assert 0<=p<=1 and k<1
    return (p-k)/(1-k)

def threshold(x,p,k,steps=64):
    """Single-table lower bound: exact rational brackets. Sharp for the two
    one-sided constraints in the stated domain, not necessarily a full box.
    Average bound uses the worst admissible reference maximum across runs.
    """
    n=sum(x);x=sorted([F(v,n)for v in x],reverse=True)
    need=required(p,k)
    summary=dict(p=p,k=k,need=need,max_class=x[0],cap_at_zero=cap(x,0,1-p),
                 mean_lower=max(F(0),need-x[0]))
    if need<=summary['cap_at_zero']:
        return dict(**summary,bracket=[F(0),F(0)])
    assert p<1 and need<=p and p>x[0]
    lo=F(0);hi=p-x[0]
    for _ in range(steps):
        mid=(lo+hi)/2
        if cap(x,mid,1-p)>=need:hi=mid
        else:lo=mid
    assert cap(x,lo,1-p)<need<=cap(x,hi,1-p)
    # The actual table with the upper endpoint realizes the requested
    # inequalities. Closed boxes checked by the caller.
    witness=extremal(x,hi,1-p)
    assert calc(witness)[3]==p and calc(witness)[4]<=k
    return dict(**summary,bracket=[lo,hi],witness=witness)

def asjson(d):
    if isinstance(d,dict):return {i:asjson(x)for i,x in d.items()}
    if isinstance(d,(list,tuple)):return [asjson(x)for x in d]
    return str(d)if isinstance(d,F)else d

def approx(d):
    if isinstance(d,dict):return {i:approx(x)for i,x in d.items()}
    if isinstance(d,(list,tuple)):return [approx(x)for x in d]
    return float(d)if isinstance(d,F)else d
