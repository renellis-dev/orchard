"""Count all partitions attaining minimum maximum group size on the LiH support."""
from pathlib import Path
from itertools import product
from collections import Counter
import sys,math,json
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import balance as a,full17 as b
def project(v):
    return a.bitset(b.pack(t)for t,z in a.id_core.items()if v>>z&1)
def pn(q):return dict(planes=[project(v)for v in q['planes']],g=0)

def coeff(sub,cols,forced=()):
    # Exact nonnegative counts with pruning as soon as a capped variable is completed.
    idx={v:i for i,v in enumerate(cols)}
    rest=Counter()
    for g,w in sub.items():
        for v in g:rest[v]+=w
    f=Counter({(0,)*len(cols):1})
    for g,n in sub.items():
        # Linear forms raised to small powers; expand as n labelled choices.
        for _ in range(n):
            h=Counter()
            for v in g:rest[v]-=1
            for p,N in f.items():
                for j in g:
                    k=idx[j]
                    if p[k]==26:continue
                    q=p[:k]+(p[k]+1,)+p[k+1:]
                    if any(q[idx[t]]+rest[t]<26 for t in forced):continue
                    h[q]+=N
            f=h
    return Counter({p[len(forced):]:v for p,v in f.items()})

def completions(D):
    L,R=sorted(g for g,n in D.items()if len(g)==2 and n==20)
    main=tuple(i for i in range(8)if i not in L+R)
    assert len(main)==4
    assert all(not set(g).intersection(L) or not set(g).intersection(R)for g in D)
    sub=[{}, {}, {}]
    for g in sorted(D,key=lambda v:(len(v),v)):
        idx=0 if set(g).intersection(L)else 1 if set(g).intersection(R) else 2
        sub[idx][g]=D[g]
    def prioritize(Q,S):
        # First singleton factors and internal edges. Keep shared trinomials early.
        return dict(sorted(Q.items(),key=lambda v:(0 if set(v[0])<=set(S) else 1,-len(v[0]),v[0])))
    f=coeff(prioritize(sub[0],L),L+main,L)
    g=coeff(prioritize(sub[1],R),R+main,R)
    h=coeff(sub[2],main)
    total=0
    for (a,b,c,d),n in f.items():
        i,j,k,l=26-a,26-b,26-c,26-d
        for (u,v,w,x),m in g.items():
            t=h.get((i-u,j-v,k-w,l-x))
            if t:total+=n*m*t
    return [len(f),len(g),len(h),total]

def alternate(D):
    # Factor the polynomial in a different way, using paired factors
    # (u+z)(v+z)=uv+z(u+v)+z^2, then Vandermonde for the last two arms.
    from math import comb as C
    from functools import lru_cache
    L,R=sorted(g for g,n in D.items()if len(g)==2 and n==20)
    b,c=sorted(g[0] for g,n in D.items()if len(g)==1 and n==8)
    a,d=[next(j for j in range(8) if D.get(tuple(sorted((j,t[0]))))==10) for t in (L,R)]
    assert len(set(L+R+(a,b,c,d)))==8
    check=Counter()
    def add(g,n):check[tuple(sorted(g))]+=n
    for (u,v),x,y in ((L,a,d),(R,d,a)):
        add((u,v),20);add((u,v,x),4);add((u,v,y),2)
        for j in (u,v):
            add((j,),4);add((j,x),10);add((j,b),5);add((j,c),5)
        add((x,b),10);add((x,c),10);add((x,b,c),2)
    add((b,),8);add((c,),8)
    assert check==D
    def paired(n):
        return [(2*n-2*i-j,i,j,C(n,i)*C(n-i,j))for i in range(n+1)for j in range(n-i+1)]
    A=Counter()
    for (x,i,j,n),(y,r,s,m),(z,p,q,l) in product(paired(10),paired(5),paired(5)):
        # e and f copies of the two free outside variables from the trinomials.
        t=26+j+s+q-44+2*(i+r+p)
        for e in range(max(0,t-2),min(4,t)+1):
            f=t-e
            w=26+j+s+q-t
            A[x+e,y,z,f]+=n*m*l*C(4,e)*C(2,f)*C(w,w//2)
    @lru_cache(None)
    def arm(power):
        # Coefficients in b after fixing the exponent of a or d.
        h=Counter()
        for i,j,t in product(range(11),range(11),range(3)):
            if i+j+t!=power:continue
            k=C(10,i)*C(10,j)*C(2,t)
            for u in range(3-t):h[10-i+u]+=k*C(2-t,u)
        return h
    @lru_cache(None)
    def finish(p,q,h):
        return sum(n*arm(q)[h-j]for j,n in arm(p).items())
    return sum(n*m*finish(26-x-D0,26-d0-X,18-y-Y)
               for (x,y,z,d0),n in A.items()for (X,Y,Z,D0),m in A.items())

def domains(y):
    p=y['planes'];last=y['tail']
    assert len(set(p))==16 and sum(p)==a.core
    assert all(x in a.planes[i]for i,h in enumerate([p[:8],p[8:12],p[12:]])for x in h)
    Z=[a.extend(t)&a.K for t in p[:8]]
    D=Counter(tuple(j for j,s in enumerate(Z) if s>>i&1) for i in a.bits(a.K&~last))
    assert () not in D and sum(D.values())==208
    assert all(a.legal(t|v) for t,v in zip(p,Z))
    # Intrinsic tail = all W words commuting with everything that has no K host.
    uncovered=a.K&~a.reduce(a.or_,Z)
    assert uncovered.bit_count()==16 and a.extend(uncovered)&a.K==last
    assert not a.extend(last)&a.S and a.legal(last|a.Z)
    L=[t|(a.extend(t)&a.S) for t in p[8:]]
    assert sum(z&a.S for z in L)==a.S and a.reduce(a.or_,L)&a.S==a.S
    assert all(z.bit_count()==32 and a.legal(z)and not (a.extend(z)&a.Z)for z in L)
    L.append(last|a.Z)
    q=[tuple(j for j,z in enumerate(L) if not a.graph[i]&z) for i in a.bits(a.minor)]
    assert a.legal(a.minor)
    sp=Counter(tuple(sorted(Counter(move).values(),reverse=True)) for move in product(*q))
    assert sum(sp.values())==20736 and sp[(1,)*6]==2880
    return D,sp
def run(d,report):
    a.build(Path(__file__).resolve().parents[4]/'cases/lih/lih_jw.json')
    patterns=report['nine']['patterns']
    assert len(patterns)==4
    D,sp=domains(patterns[0])
    stabs=[];C=[]
    for v in patterns:
        maps=list(b.isomorphisms(pn(patterns[0]),pn(v)))
        assert len(set(tuple(w)for w in maps))==32
        stabs.append(len(maps))
        F,u=domains(v)
        assert u==sp
        C.append(completions(F))
        assert alternate(F)==C[-1][-1]
    assert all(c[-1]==C[0][-1] for c in C)
    orbit=8*24**4//stabs[0]
    H=orbit*C[0][-1]
    return dict(stabilizers=stabs,orbit=orbit,table=[[list(k),v] for k,v in sorted(D.items())],
                layouts=[[list(k),v]for k,v in sorted(sp.items())],counts=C,
                peak=H*sum(sp.values()),major=H*sp[(1,)*6])
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run Python without -O')
    got=run(ROOT/'data',a.load(ROOT/'logs'/'balance.json'))
    assert got==a.load(ROOT/'logs'/'count42.json')
    print('PASS minimum-peak / least-majorized',got['peak'],got['major'])
