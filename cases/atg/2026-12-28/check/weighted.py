"""Independent, integer-based verification of the finite certificates in N.
No optimizer, external package or precomputed collision counts are used.
"""
from array import array
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import isqrt
from pathlib import Path
import json
from bounds import log2,root

CUT=Q('2.9058501455')
RND=1<<72
DEN=1<<24
A_DEN=10**10

def updiv(i,j):
    return -((-i)//j)

def upscaled(num,den):
    # Upper bounds, scaled by RND, for (num/den)^(-1/2^i).
    x=updiv(den*RND,num)
    out=[x]
    for _ in range(24):
        y=isqrt(x*RND)
        if y*y<x*RND:y+=1
        assert (y-1)**2 < x*RND <= y*y
        out.append(y)
        x=y
    return out

def negpow(row,u):
    # (num/den)^(-u/2^24), rounded up with positive quantities only.
    assert u>=0 and len(row)==25
    y=RND
    for _ in range(u//DEN):
        y=updiv(y*row[0],RND)
    b=u%DEN
    while b:
        k=b.bit_length()-1
        y=updiv(y*row[24-k],RND)
        b-=1<<k
    return y

def collision_masks(n):
    # x'=x xor d, y=x xor g, y'=x xor g xor d. The masks d and g are disjoint.
    ans=[(0,0)]
    for i in range(n):
        ans=[(d|a<<i,g|b<<i) for d,g in ans for a,b in [(0,0),(1,0),(0,1)]]
    assert len(ans)==len(set(ans))==3**n and not any(d&g for d,g in ans)
    return ans

def small_example():
    h=[[7,4,4,2],[4,7,2,4],[4,2,7,4],[2,4,4,7]]
    p=[7,11,11,7]
    q=[11,7,7,11]
    assert sum(p)==sum(q)==36
    assert 3*sum(a*a for a in p)<36**2
    norm=sum(p[x]*q[y]*h[x][y] for x,y in product(range(4),repeat=2))
    assert norm>0
    acc=Counter()
    for x in range(4):
        for d,g in collision_masks(2):
            u,y,v=x^d,x^g,x^g^d
            z=h[x][y]*h[u][v]*h[x][3-v]*h[u][3-y]
            acc[z]+=p[x]*q[y]*p[u]*q[v]
    # Bound (norm^4/(36^8*z))^(1/7) up by its next multiple of 2^-72.
    s=0
    for z,w in acc.items():
        lo,hi=0,8*RND
        num=norm**4*RND**7
        den=36**8*z
        assert hi**7*den>num
        while hi-lo>1:
            t=(hi+lo)//2
            if t**7*den>num:hi=t
            else:lo=t
        assert lo**7*den<=num<hi**7*den
        s+=w*hi
    z=Q(s,36**4*RND)
    D=Q(19,14)-root(2)/4
    below=Q(s-sum(acc.values()),36**4*RND)
    r=-log2(z)/D
    assert (-log2(below)/D).b<Q('2.90425692035')
    r.inside('2.90425692034','2.90425692035')
    print('N | 36 local tuples. Normalizer',norm,'multiplicities',sorted(acc.items()))
    print('N | Small lower certificate',r.show(13))

def generators():
    data=[
        ([1,2,9,5,4,6,8,7,3,0],216),
        (list(range(10)),1023),
        ([0,3,6,1,4,7,2,5,8,9],0),
        ([1,2,0,4,5,3,7,8,6,9],0),
        ([0,2,1,3,5,4,6,8,7,9],0)]
    ans=[]
    for seq,m in data:
        assert sorted(seq)==list(range(10)) and 0<=m<1024
        a=[m^sum(((x>>t)&1)<<i for i,t in enumerate(seq)) for x in range(1024)]
        assert len(set(a))==1024
        assert all(a[x^1023]==a[x]^1023 for x in range(1024))
        ans.append(a)
    return ans

def orbit_ids(gen,pairs):
    n=1024**(1+pairs)
    ids=array('i',[-1])*n
    reps=[]
    sizes=[]
    for i in range(n):
        if ids[i]!=-1:continue
        v=len(reps)
        reps.append(i)
        ids[i]=v
        todo=[i]
        for z in todo:
            x=z>>10
            y=z&1023
            for f in gen:
                k=(f[x]<<10)+f[y] if pairs else f[y]
                if ids[k]==-1:
                    ids[k]=v
                    todo.append(k)
                else:
                    assert ids[k]==v
        sizes.append(len(todo))
    assert sum(sizes)==n
    return ids,reps,sizes

def large_table(spec):
    gen=generators()
    idx,rep,sizes=orbit_ids(gen,False)
    pair,pr,ps=orbit_ids(gen,True)
    assert rep==[0,1,3,7,10,14,78,84,118,238]
    p=spec['probability_x'];q=spec['probability_y'];w=spec['tilt']
    assert len(p)==len(q)==len(rep)==10 and len(w)==len(pr)==1248
    assert all(type(i)==int and i>0 for i in p+q+w)
    p=[p[k] for k in idx];q=[q[k] for k in idx]
    assert p[::-1]==p and q[::-1]==q
    for row in p,q:assert sum(x*x for x in row)*256 < sum(row)**2
    norm=sum(k*p[x>>10]*q[x&1023]*v for k,x,v in zip(ps,pr,w))
    pq=sum(p)*sum(q)
    masks=collision_masks(10)
    table=Counter()
    count=0
    for x,size in zip(rep,sizes):
        for d,g in masks:
            u,y,v=x^d,x^g,x^g^d
            l1,l2=pair[(x<<10)+y],pair[(u<<10)+v]
            r1,r2=pair[(x<<10)+1023-v],pair[(u<<10)+1023-y]
            key=(min(l1,l2),max(l1,l2),min(r1,r2),max(r1,r2))
            table[key]+=size*p[x]*p[u]*q[y]*q[v]
            count+=size
    assert count==6**10 and len(table)==26102
    print('N |',len(rep),'word orbits,',len(pr),'pair orbits,',count,'tuples in',len(table),'weighted classes.')
    rows=[upscaled(v*pq,norm) for v in w]
    terms=[(*k,c) for k,c in table.items()]
    def evaluate(u,v):
        l=[negpow(row,u) for row in rows]
        r=[negpow(row,v) for row in rows]
        numerator=sum(c*l[i]*l[j]*r[k]*r[m] for i,j,k,m,c in terms)
        return Q(numerator,pq**2*RND**4)
    return evaluate
def single_bit(u,v,x,y):
    assert 0<x<DEN and 0<y<DEN
    a,b=(negpow(upscaled(DEN+e*x,DEN),2*u) for e in (1,-1))
    c,d=(negpow(upscaled(DEN+e*y,DEN),2*v) for e in (1,-1))
    return Q(a*d+b*c+a*c,8*RND**2)

def factor(end,u,v,g):
    a=Q(end,A_DEN)
    c,b=root((1+a)/2),root((1-a)/2)
    x,y,h=Q(u,DEN),Q(v,DEN),Q(g,DEN)
    assert 0<h<1 and x>=0 and y>=0
    return (Q(3,2)+x+y-c*(root(x*(x+h))+(1-h)/2)
        -b*(root(y*(y+1-h))+h/2))

def angle_check():
    data=json.loads(Path(__file__).with_name('orbits.json').read_text(encoding='ascii'))
    evaluate=large_table(data)
    t=2287651
    z=evaluate(t,t)
    value=-2*log2(z)/10/factor(0,t,t,DEN//2)
    value.inside('2.9058501464','2.9058501465')
    assert value.a>CUT
    print('N | Orthogonal symmetric lower certificate',value.show(15))
    lo=0
    for name,size,f,N in [('symmetric',10,evaluate,24),('one_bit',1,single_bit,6)]:
        checked=[]
        assert len(data[name])==N
        for hi,u,v,g,*extra in data[name]:
            assert all(type(t)==int for t in (hi,u,v,g,*extra))
            assert lo<hi<=A_DEN and len(extra)==(0 if size==10 else 2)
            if hi==A_DEN: assert v==0
            Z=f(u,v,*extra)
            assert 0<Z<1
            t=-2*log2(Z)/size
            for a in (lo,hi):
                d=factor(a,u,v,g)
                assert d.a>0
                lb=t/d
                assert lb.a>CUT,(name,a,lb.show())
                checked.append(lb.a)
            lo=hi
        print('N |',name,N,'closed cosine intervals. Minimum certified endpoint >',min(checked)*10**12//1,'/10^12.')
    assert lo==A_DEN

if __name__=='__main__':
    small_example()
    angle_check()
    print('All weighted certificates passed.')
