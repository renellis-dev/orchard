"""Rate-only cases J100 and J182, exploratory, no changes to the screen.
Integer counts and Fraction arithmetic everywhere in the verification.
"""
from pathlib import Path
import sys,math,itertools
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import load,dump,r
from bounds import F,cell,calc
from concentration import asjson
B=r/'transfer'
tables=load(B/'post-source.json')
def inside(x,token):
    l,h=cell(token,100)
    return l<=x<=h
def scores(X):
    n,d,s,p,k=calc(X)
    a=list(map(sum,X));b=list(map(sum,zip(*X)));t=[X[i][i]for i in range(len(X))]
    assert min(a+b)>0
    return [p]+[F(z,v)for v1 in (b,a)for z,v in zip(t,v1)]+[k]
def fill(n,m,t):
    a=[u-z for u,z in zip(n,t)];b=[v-z for v,z in zip(m,t)]
    k=len(t);E=sum(a);assert min(a+b)>=0 and E==sum(b)
    D=[[t[i]if i==j else 0 for j in range(k)]for i in range(k)]
    if max(u+v for u,v in zip(a,b))>E:return None
    # At every step include all saturated vertices among the two endpoints.
    while E:
        i,j=next((i,j) for i in range(k)for j in range(k)if i!=j and a[i] and b[j]
             and all(h in (i,j)or a[h]+b[h]<E for h in range(k)))
        v=min([a[i],b[j]]+[E-a[h]-b[h]for h in range(k)if h not in (i,j)])
        D[i][j]+=v;a[i]-=v;b[j]-=v;E-=v
    assert list(map(sum,D))==n and list(map(sum,zip(*D)))==m
    return D
def brute():
    # Check small off-diagonal fills against *all* contingency tables.
    seen=bad=tested=0
    for K,L in ((2,10),(3,8),(4,5)):
        cells=[(i,j)for i in range(K)for j in range(K)if i!=j]
        for size in range(L+1):
            def vec(s):return tuple(s.count(i)for i in range(K))
            opts=list(map(vec,itertools.combinations_with_replacement(range(K),size)))
            actual=set()
            for seq in itertools.combinations_with_replacement(cells,size):
                seen+=1
                actual.add(tuple(vec([q[j]for q in seq])for j in [0,1]))
            for a,b in itertools.product(opts,repeat=2):
                ok=fill(list(a),list(b),[0]*K)
                assert (ok is not None)==((a,b)in actual)
                tested+=1;bad+=int(ok is None)
    return dict(tables=seen,pairs=tested,infeasible=bad)
def car():
    p=tables['J100']['tables']['2']
    n=[int(x[-1])for x in p[1:5]];N=sum(n)
    T=int(p[-1][-1])
    count=lambda m:[u for u in range(m+1)if inside(F(u,m),p[-1][1])]
    assert N==800 and T==400 and count(T)==[] and count(N)==[791]
    poss=[[(z,y)for z in range(x+1)if inside(F(z,x),row[3])
        for y in range(max(1,z),N+1)if inside(F(z,y),row[2])and inside(F(2*z,x+y),row[4])]
        for x,row in zip(n,p[1:5])]
    assert list(map(len,poss))==[1]*4
    t,m=map(list,zip(*(v[0]for v in poss)))
    X=fill(n,m,t)
    # All integer solutions: zero FN in first two rows, exactly one in third.
    variants=[]
    for j in (0,1,3):
        U=[[t[a]*int(a==b)for b in range(4)]for a in range(4)]
        U[2][j]+=1
        for i in range(3):U[3][i]=m[i]-sum(row[i]for row in U[:3])
        if min(sum(U,[]))>=0 and list(map(sum,U))==n and list(map(sum,zip(*U)))==m:variants.append(U)
    assert variants==[X]
    s=scores(X)
    f=[F(2*z,x+y)for x,y,z in zip(n,m,t)]
    agg=[s[0]]+[sum(z)/4 for z in (s[1:5],s[5:9],f)]
    assert all(inside(a,b)for a,b in zip(agg,p[-1][1:5]))
    assert all(inside(a,row[1])for a,row in zip(s[5:9],p[1:5]))
    return dict(sample=n,total=N,printed=T,diagonal=t,predicted=m,matrix=X,
                macro=agg[1:],accuracy=s[0],counts=[count(T),count(N)],number=len(variants))
def dual(a,lo,q):
    for size in range(2,5):
        h=F(sum(a[:size]),size)
        v=sum((x-h)**2 for x in a[:size])
        l=max(F(0),(2*(lo-h)-q*(a[0]-h))/v)
        nu=(2-q)/size-l*h
        x=[max(F(0),(l*t+nu+(q if i==0 else 0))/2)for i,t in enumerate(a)]
        if sum(x)==1 and sum(t*z for t,z in zip(x,a))>=lo:
            c=l*lo+nu-sum(t*t for t in x)
            assert sum(t*t for t in x)-q*x[0]==c
            return c,x,l,nu
    raise ValueError

def boxes(row):
    a=list(zip(*[x.split('/')for x in row[-5:-1]]))
    return [cell(x,100)for x in [row[-6]]+list(a[0])+list(a[1])]+[cell(row[-1])]
def average_check(X,row):
    assert len(X)==9 and len({str(v)for v in X})==9
    assert len({tuple(map(sum,v))for v in X})==1
    assert all(type(z)is int and z>=0 for V in X for v in V for z in v)
    values=list(map(scores,X))
    means=[sum(a)/len(X)for a in zip(*values)]
    assert all(l<x<h for x,(l,h)in zip(means,boxes(row)))
    return means,values
def water(i,row,x):
    d=boxes(row)
    g=[u[0]-p[1]for u,p in zip(d[1:5],d[5:9])]
    assert min(g)>0
    a=[u[1]for u in d[5:9]];lo,hi=d[0];k=d[-1][0]
    assert a==sorted(a,reverse=True)
    floor=(lo-a[1])/(a[0]-a[1])
    assert floor>F(1,2)
    q=F((363,348,272,328)[i],1000)
    b=(hi-k)/(1-k)
    val,ref,mult,nu=dual(a,lo,q)
    assert mult>=0 and val>b and lo>1-q
    means,values=average_check(x,row)
    assert min(v[0]for v in values)<1-q
    return dict(year=1994+i*10,min_gap=min(g),water_min=floor,oa_below=1-q,implied_chance_max=b,
        under_null=val,dual=[mult,nu],relaxed_ref=ref,means=means,run_accuracy=[v[0]for v in values],
        row_counts=list(map(sum,x[0])))
def two_check(i,row):
    x=load(B/'two.json')[i]
    assert len(x)==2
    assert all(sum(map(sum,t))==1000 and all(type(a)==int and a>=0 for z in t for a in z)for t in x)
    d=boxes(row)
    s=list(map(scores,x));mu=[(a+b)/2 for a,b in zip(*s)]
    assert all(l<v<h for v,(l,h)in zip(mu,d))
    for z in s:
        for j in (0,9):assert d[j][0]<z[j]<d[j][1]
    assert s[0][0]==s[1][0]
    # Lower bound on total variation between the two reference distributions.
    # Use r_hi on the mean term, r_lo on the contrast.
    lo,hi=d[0];k=d[9][0]
    R2=(hi-k)/(1-k)+(1-lo)**2/2-F(1,4)
    res=[]
    for cells,f in [(d[5:9],lambda t:list(map(sum,t))),(d[1:5],lambda t:list(map(sum,zip(*t))))]:
        a=[h for l,h in cells]
        u=sum(a)/4;v=sum((z-u)**2 for z in a)
        B2=u+(1-lo)*(max(a)-min(a))/2
        c=1-sum(sorted(l for l,h in cells)[:2])/2
        def excluded(n):
            gap=lo-B2-c*F(n,1000)
            return gap>0 and gap**2>R2*v
        need=next(n for n in range(1001)if not excluded(n))
        seen=sum(abs(p-q)for p,q in zip(*map(f,x)))//2
        assert seen>=need>0
        res.append(dict(minimum_per_mille=need,achieved=seen,base=B2,radius_times_variance=R2*v,coefficient=c))
    return dict(oa=s[0][0],kappas=[e[-1]for e in s],average=mu,reference=res[0],prediction=res[1])
def run():
    x=load(B/'nine.json')
    return asjson(dict(J100=car(),test=brute(),two=[two_check(i,row)for i,row in enumerate(tables['J182']['tables']['3'][1:])],J182=[water(i,row,x[i])for i,row in enumerate(tables['J182']['tables']['3'][1:])]))
if __name__=='__main__':
    out=run();dump(B/'rates.json',out)
    print(out['J100'],out['test'])
    for x in out['J182']:print(x['year'],x['row_counts'],list(map(lambda a:round(100*float(F(a)),7),x['means'])),
                                [round(float(F(a)),6)for a in x['run_accuracy'][:2]])
