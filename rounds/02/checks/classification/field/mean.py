"""Exact convex hull of (unweighted OA, ordinary Cohen kappa) for repeated
runs with one fixed, nondegenerate reference distribution. Row=reference.
Witnesses use at most two tables for either endpoint. Importable offline.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import r,load,dump
from bounds import F,calc,cell
from concentration import required,steep,tv,asjson
import itertools

def ordered(x):
    n=sum(x)
    assert len(x)>=2 and 0<=min(x)<=max(x)<n
    return sorted([F(v,n) for v in x],reverse=True)

def curve(x,p,lower=True):
    a=ordered(x)
    if not lower:a.reverse()
    p=F(p)
    assert 0<=p<=1
    M,z=a[:2]
    s=M-(M-z)*max(0,M-p)
    return (p-s)/(1-s)

def hull(x,p):
    return curve(x,p),curve(x,p,False)

def constant(x,i):
    return [[z*int(j==i) for j in range(len(x))] for z in x]

def perfect(x):
    return [[z*int(j==i)for j in range(len(x))] for i,z in enumerate(x)]

def avg(parts):
    assert sum(t for t,x in parts)==1 and all(t>=0 for t,x in parts)
    ref=list(map(sum,parts[0][1]))
    assert all(list(map(sum,x))==ref for t,x in parts)
    vals=[calc(x)[3:] for t,x in parts]
    return [sum(u[j]*t for u,(t,x) in zip(vals,parts)) for j in [0,1]]

def endpoint(x,p,lower=True):
    a=ordered(x);p=F(p)
    i,j=(0,1)if lower else (len(a)-1,len(a)-2)
    M=a[i];base=constant(a,i)
    if p>=M:
        t=(p-M)/(1-M)
        parts=[(t,perfect(a)),(1-t,base)]
    else:
        base[i][i]=p;base[i][j]=M-p
        parts=[(1,base)]
    assert avg(parts)==[p,curve(x,p,lower)]
    return parts

def mean_adjust(x,p,k):
    """Sharp edit radius for a nonnegative target k<=p<1 whenever
    the required effective prevalence is at least the current minimum.
    All tables have one common new reference distribution.
    """
    assert 0<=k<=p<1
    a=ordered(x);u=required(p,k)
    assert u>=a[-1]
    t=max(F(0),u-a[0]);b=steep(a,t)
    assert tv(a,b)==t and min(b)<=u<=max(b)
    j=F(1) if b[0]==b[-1]else (u-b[-1])/(b[0]-b[-1])
    out=[(k,perfect(b)),(j*(1-k),constant(b,0)),((1-j)*(1-k),constant(b,len(a)-1))]
    assert avg(out)==[p,k]
    return dict(t=t,ref=b,probabilities=[v for v,x in out],classes=[0,len(b)-1],p=p,k=k)

def check():
    # Exhaust each nonnegative integer table in a test range. With a
    # fixed margin all mixtures have the same x, so checking single points
    # and exact convexity on the grid also captures arbitrary grid mixtures.
    hist=set();seen=set();checked=constant_ref=0;common={}
    for K,h in [(2,12),(3,9),(4,5)]:
        for n in range(1,h+1):
            for t in itertools.combinations_with_replacement(range(K*K),n):
                rows=[0]*K;cols=[0]*K;d=0
                for pos in t:
                    i,j=divmod(pos,K)
                    rows[i]+=1;cols[j]+=1;d+=i==j
                if max(rows)==n:
                    constant_ref+=1;continue
                a=tuple(sorted(rows,reverse=True));hist.add(a)
                if (a,d) not in common:common[a,d]=hull(a,F(d,n))
                l,u=common[a,d]
                S=sum(i*j for i,j in zip(rows,cols))
                assert l<=F(n*d-S,n*n-S)<=u
                checked+=1
    for a in sorted(hist):
        n=sum(a)
        seq=[common[a,i] for i in range(n+1)]
        for i in range(n+1):
            endpoint(a,F(i,n));endpoint(a,F(i,n),False)
        for i in range(n-1):
            left,mid,right=seq[i:i+3]
            assert left[0]+right[0]>=2*mid[0] and left[1]+right[1]<=2*mid[1]
    return dict(tables=checked,disjoint_degenerate=constant_ref,references=len(hist),pairs=len(common))
def run(examples):
    a=check()
    for j in (7,8,9):
        tag='L396.'+str(j);u=examples[tag]
        b=list(map(sum,zip(*u['x'])))
        p,q=cell(u['oa']);k,h=cell(u['k'])
        a[tag]=dict(minimum=hull(b,p)[0],maximum=hull(b,q)[1],adjust=mean_adjust(b,p,h))
    return a
if __name__=='__main__':
    out=run(load(r/'field/examples.json'))
    dump(r/'field/mean.json',asjson(out))
    for tag,v in out.items():
        print(tag,*(list(map(float,[v['minimum'],v['maximum'],v['adjust']['t']]))if isinstance(v,dict)else[v]))
