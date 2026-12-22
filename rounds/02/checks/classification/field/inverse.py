"""Support for integer checks and an aggregation counterexample. All sums exact."""
import sys,itertools,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from bounds import *
def example():
    good=[[7,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,3]]
    mid=[[1,6,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,3]]
    maps=[good]*4+[mid]
    pooled=[[sum(a[i][j] for a in maps)for j in range(4)]for i in range(4)]
    assert all(list(map(sum,t))==[7,1,1,3]for t in maps)
    n=len(maps);z=list(map(calc,maps))
    mean=[sum(u[i] for u in z)/n for i in (3,4)]
    assert mean==[F(9,10),F(22,25)] and not box(4,*cell('90.0%'),*cell('0.88'))
    pool=calc(pooled)
    s=[F(a[2],a[0]**2)for a in z]
    sp=F(pool[2],pool[0]**2)
    gap=sum(s)/n-sp;cov=sum(x*y[4]for x,y in zip(s,z))/n-sum(s)*mean[1]/n
    assert gap==0 and (pool[4]-mean[1])*(1-sp)==gap*(1-mean[1])-cov
    return dict(full=good,one=mid,multi=pooled,data=[tuple(map(str,z[i]))for i in (0,4)],mean=list(map(str,mean)),aggregate=list(map(str,pool)),covariance=str(cov))
def binary_boxes(N,D,a,b):
    """Exact witness for integral 2x2 given a closed interval of dot scores."""
    E=N-D
    if E==0:raise ValueError('test perfect agreement separately')
    for x in range(D//2+1):
        # 2*S=N*N+(2*x-D)^2-(2*y-E)^2, |2*y-E|=E mod 2
        T=N*N+(2*x-D)**2
        if T<2*a:continue
        top=min(E,math.isqrt(T-2*a))
        top-=(top-E)%2
        if top<0 or top*top<T-2*b:continue
        y=(E+top)//2
        M=[[x,y],[E-y,D-x]]
        z=calc(M);assert z[:2]==(N,D)and a<=z[2]<=b
        return M
    return None
def one_pair(K,N,D,a,b):
    """Construct an integer witness with only two off-diagonal cells.
    Failure is inconclusive when K>2. Follows a path of bounded step size.
    Output uses at most K+2 nonzero cells."""
    E=N-D
    if E<=0:raise ValueError('need D<N')
    if K==2:return binary_boxes(N,D,a,b)
    diag=distribute(K,D,E)
    def score(d,j=0):return sum(t*t for t in d)+E*(d[0]+d[1])+2*j*(E-j)
    def finish(v,j=0):
        M=[[0]*K for _ in range(K)]
        for i,t in enumerate(v):M[i][i]=t
        M[0][1]=E-j;M[1][0]=j
        z=calc(M);assert z[:2]==(N,D) and a<=z[2]<=b
        return M
    def first(n,fn):
        # Quadratic is convex and starts below a, or monotonic on [0,n].
        if fn(0)>=a:return 0
        if fn(n)<a:return None
        l=0;h=n
        while h-l>1:
            t=(l+h)//2
            if fn(t)<a:l=t
            else:h=t
        return h
    for i in range(1,K):
        def to(t):
            v=list(diag);v[i]-=t;v[0]+=t;return v
        p=first(diag[i],lambda x:score(to(x)))
        if p is not None and score(to(p))<=b:return finish(to(p))
        diag=to(diag[i])
    j=first(E//2,lambda x:score(diag,x))
    if j is not None and score(diag,j)<=b:return finish(diag,j)
    lo,hi=int_dots(K,N,D)
    assert min(b,hi)-max(a,lo)+1 < max(2*(E-1),N+D-2)
    return None
def side(margins,d,upper=False):
    """Sharp numerator endpoint with one specified margin and trace d."""
    n=sum(margins);k=len(margins);e=n-d
    assert k>=2 and all(t>=0 and type(t)is int for t in margins)and 0<=d<=n
    best=max if upper else min
    change=[]
    for i,v in enumerate(margins):
        delta,j=best((w-v,j) for j,w in enumerate(margins) if j!=i)
        change.append((delta,i,j))
    M=[[0]*k for _ in range(k)]
    for i,v in enumerate(margins):M[i][i]=v
    for delta,i,j in sorted(change,reverse=upper):
        use=min(margins[i],e);e-=use
        M[i][i]-=use;M[i][j]=use
    assert calc(M)[:2]==(n,d)
    return M
def test():
    cases=holes=known=0;binsets={}
    from collections import defaultdict
    for k,limit in [(2,12),(3,8),(4,5)]:
        for n in range(1,limit+1):
            vals=defaultdict(set);fixed=defaultdict(set)
            for bag in itertools.combinations_with_replacement(range(k*k),n):
                r=[0]*k;c=[0]*k
                d=0
                for t in bag:
                    i,j=divmod(t,k);r[i]+=1;c[j]+=1;d+=i==j
                z=sum(u*v for u,v in zip(r,c))
                vals[d].add(z);fixed[tuple(r),d].add(z)
            for (r,d),V in fixed.items():
                assert min(V)==calc(side(r,d))[2] and max(V)==calc(side(r,d,True))[2]
                known+=1
            for D in range(n):
                lo,hi=int_dots(k,n,D)
                for z in range(lo,hi+1):
                    cases+=1
                    res=one_pair(k,n,D,z,z)
                    if res is None:
                        holes+=z not in vals[D]
                        if k==2:assert z not in vals[D]
                    else:assert z in vals[D]
                step=max(2*(n-D-1),n+D-2,1)
                for a in range(lo,hi-step+2):
                    assert one_pair(k,n,D,a,a+step-1) is not None
    return dict(example=example(),test_count=cases,actual_holes=holes,margin_cases=known)
if __name__=='__main__':
    out=test()
    log=Path(__file__).resolve().parent/'logs'/'inverse.json'
    if log.is_file():
        assert json.loads(json.dumps(out))==json.loads(log.read_text(encoding='utf8'))
        print('PASS',out['margin_cases'],'one-margin tests and aggregation.')
    else:print(json.dumps(out))
