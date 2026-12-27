"""Finite checks for K and L. All certificates use integers or rational intervals.
The scripts verify particular instances. They do not prove the general theorems.
"""
from fractions import Fraction as Q
from itertools import combinations,product,accumulate
from random import Random
from math import prod
from functools import lru_cache
from bounds import log2,iv
from recovery import pivots

log2=lru_cache(maxsize=None)(log2)

def negentropy(x,slots):
    assert 0<=x<=1 and slots>=0
    if not x:return iv(0)
    assert slots>0
    return x*log2(x/slots)

def mode(m,s):
    return min(Q(1,m),s/(m-1))

def deficit(m,s,x):
    assert 2<=m and 0<=x<=s<=1
    y=max(1-s,(1-x)/(m-1))
    return log2(m)+negentropy(x,1)+negentropy(y,1)+negentropy(1-x-y,m-2)

def bracket(ds,lo,hi,over,under):
    """Infeasibility via successive upper bounds. Feasibility by explicit laws."""
    assert sorted(ds)==list(ds)
    sizes=[prod(ds[i:]) for i in range(len(ds))]
    assert len(under)<=len(ds) and len(over)<len(ds)
    s=Q(1)
    for m,t in zip(sizes,over):
        t=Q(t)
        assert t>=mode(m,s)
        assert deficit(m,s,t).a>Q(lo),(m,s,'wrong upper cutoff')
        s=t
    m=sizes[len(over)]
    assert deficit(m,s,mode(m,s)).a>Q(lo),(m,s,'not ruled out')
    s=Q(1)
    for j,m in enumerate(sizes):
        x=Q(under[j]) if j<len(under) else mode(m,s)
        assert deficit(m,s,x).b<Q(hi),(m,s,x,'witness failed')
        s=x
    print('L ',ds,'worst rate strictly between',lo,'and',hi)

def numerical():
    bracket((2,2,2),'0.37214366897','0.37214366898',
            ['.41217740437946','.15731872461'],['.4121774043837','.15731872466'])
    bracket((2,2,2,2),'0.90493356017','0.90493356019',
            ['.462723766918','.215976333971'],['.462723766923','.215976333986'])
    bracket((3,3,3),'1.00173871917','1.00173871920',
            ['.4091878887485','.103434543176'],['.4091878887555','.10343454322'])
    bracket((2,4,8),'1.93561666660','1.93561666663',
            ['.4872496341781','.156340026258'],['.487249634183','.156340026272'])
    # Upper bounds for sums of independent label blocks on three binary leaves.
    for m,first in [(3,Q(1,2)),(4,Q(1,2)),(5,Q(2,5)),(6,Q(1,6)),(7,Q(1,7)),(8,Q(1,8))]:
        rest=(1-first)/(m-1)
        minusH=negentropy(first,1)+negentropy(1-first,m-1)
        for j,r in enumerate((8,4,2)):
            p=first if j==0 else rest
            assert (log2(r)+minusH-p*log2(max(1,r-m+1))).b<Q('.37')
    print('L  direct sums, 3 through 8 blocks: all certified below 0.37')

def allowed(m,n):
    # x is label 0 and y is label 1. No transition is counted twice.
    return tuple((i,j) for i,j in product(range(m),range(n)) if i==0 or j==1)

def fullgraphs(m,n):
    for flags in range(1,1<<(m*n)):
        edges=tuple((i,j) for i,j in product(range(m),range(n)) if flags & (1<<(i*n+j)))
        if len({i for i,j in edges})==m and len({j for i,j in edges})==n:yield edges

def layer_values(G,C):
    now=list(C[0])
    rows=[]
    a=b=0
    for k,cost in enumerate(C):
        if k:
            incoming=[None]*len(cost)
            for i,j in G[k-1]:
                if incoming[j] is None or incoming[j]<now[i]:incoming[j]=now[i]
            assert min(incoming)>=a and max(incoming)==b
            now=[v+w for v,w in zip(cost,incoming)]
        na,nb=min(now),max(now)
        row=[na-a,nb-b]+[nb-a]*(len(cost)-2)
        before=list(accumulate(sorted(cost)))
        after=list(accumulate(sorted(row)))
        assert all(x<=y for x,y in zip(before,after))
        rows.append(row)
        a,b=na,nb
    return b,rows

def check_layers():
    rng=Random(241177)
    count=0
    def go(G,d):
        C=[[rng.randrange(-6,7) for _ in range(n)] for n in d]
        w,rows=layer_values(G,C)
        H=[allowed(m,n) for m,n in zip(d,d[1:])]
        v,_=layer_values(H,rows)
        assert v<=w
    for r in (2,3):
        graphs=list(fullgraphs(r,r))
        assert len(graphs)=={2:7,3:265}[r]
        for g,h in product(graphs,repeat=2):
            go([g,h],[r]*3);count+=1
    for n in range(2,10):
        for _ in range(128):
            d=[rng.randrange(2,9) for _ in range(n)]
            graph=[]
            for a,b in zip(d,d[1:]):
                E={(i,rng.randrange(b)) for i in range(a)}
                E.update((rng.randrange(a),j) for j in range(b))
                graph.append(E)
            go(graph,d);count+=1
    print('L  graphs with integer vertex costs and sorted prefixes',count)

def witness(dims):
    out=[(j,) for j in range(dims[0])]
    for m in dims[1:]:
        out=[u+(t,) for u in out for t in range(m) if u[-1]==0 or t==1]
    return [(w[0],*zip(w,w[1:]),w[-1]) for w in out]

def cutrank(words,mask):
    def select(x,m):return tuple(v for i,v in enumerate(x) if m&(1<<i))
    rows={x:i for i,x in enumerate(dict.fromkeys(select(z,mask) for z in words))}
    cols={x:i for i,x in enumerate(dict.fromkeys(select(z,~mask) for z in words))}
    M=[[0]*len(cols) for _ in rows]
    for z in words:M[rows[select(z,mask)]][cols[select(z,~mask)]]+=1
    return len(pivots(M))

def check_tensors():
    for ds in [(2,),(2,4),(2,2,2),(3,3,3),(2,2,2,2),(2,2,2,2,2),(1,2,2)]:
        d=[prod(ds[i:]) for i in range(len(ds))]
        words=witness(d)
        assert len(words)==len(set(words))==sum(d)-len(d)+1
        for mask in range(1,1<<len(ds)):
            rank=cutrank(words,mask<<1)
            first=(mask&-mask).bit_length()-1
            assert rank>=d[first]>=prod(r for i,r in enumerate(ds) if mask&(1<<i))
            if mask==(1<<len(ds))-(1<<first):assert rank==d[first]
        if ds==(2,2,2):
            cuts=[cutrank(words,mask<<1) for mask in range(1,8)]
            assert [cutrank(words,1<<i) for i in range(4)]==[8,11,5,2]
            print('L  binary extremizer',len(words),'terms, seven cut ranks',cuts)
    print('L  all cuts checked for 7 explicit tensors')


def determinant(m):
    if len(m)==1:return m[0][0]
    return sum((-1)**j*v*determinant([r[:j]+r[j+1:] for r in m[1:]])
               for j,v in enumerate(m[0]) if v)

def wedge_scores(m,a,b):
    n=len(a)
    out=[]
    for k in range(1,n+1):
        idx=list(combinations(range(n),k))
        scores=[sum(a[i] for i in I)+sum(b[j] for j in J)
                for I in idx for J in idx
                if determinant([[m[i][j] for j in J] for i in I])]
        out.append(max(scores))
    return out

def flagcheck():
    rng=Random(283305)
    count=0
    for n in range(2,6):
        for _ in range(42):
            p=list(range(n))
            rng.shuffle(p)
            a,b=([rng.randrange(-5,6) for i in range(n)] for j in range(2))
            M=[[int(p[i]==j) for j in range(n)] for i in range(n)]
            # Replace one vector by itself plus a vector of no lower weight.
            for step in range(10*n):
                j,k=rng.sample(range(n),2)
                z=rng.choice((-1,1))
                if step%2:
                    if a[j]>a[k]:j,k=k,j
                    M[j]=[v+z*w for v,w in zip(M[j],M[k])]
                else:
                    if b[j]>b[k]:j,k=k,j
                    for row in M:row[j]+=z*row[k]
            H=wedge_scores(M,a,b)
            assert H==list(accumulate(sorted([a[i]+b[p[i]] for i in range(n)],reverse=True)))
            c,d=([rng.randrange(-5,6) for i in range(n)] for j in range(2))
            K=wedge_scores(M,c,d)
            A=[x+y for x,y in zip(a,c)]
            B=[x+y for x,y in zip(b,d)]
            L=wedge_scores(M,A,B)
            assert all(x+y>=z for x,y,z in zip(H,K,L)) and H[-1]+K[-1]==L[-1]
            count+=1
    print('K  paired flags, exterior maxima and midpoint comparisons',count)


def run():
    if not __debug__:raise RuntimeError('Run without -O')
    flagcheck()
    numerical()
    check_layers()
    check_tensors()
    print('All path checks passed.')

if __name__=='__main__':run()
