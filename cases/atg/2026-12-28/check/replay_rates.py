"""Recompute Q/R in 45-digit Decimal arithmetic from the JSON data.
Different evaluation from the integral lower-bound tests. This is a numerical
cross-check, not a replacement proof or an external peer review.
"""
import itertools, json
from pathlib import Path
from decimal import Decimal as D, getcontext
from functools import lru_cache
from math import comb
from fractions import Fraction as Q
if not __debug__: raise RuntimeError("assertions required")
getcontext().prec=45
F=D(2).ln()
eps=D('1e-28')
two=D(2)
@lru_cache(None)
def lg(x):
    return D(x).ln()/F
def ent(probs):
    return -sum(p*lg(p) for p in probs if p)
def cells(n,x):
    m=n//2 if x else n
    cap=x if x else (n,n,n)
    return sorted((i,m-i-k,k) for k in range(min(m,cap[2])+1) for i in range(min(m-k,cap[0])+1) if m-i-k<=cap[1])
def data(mode,x,n,record):
    support=cells(n,x)
    keys=[sorted(set(row[i] for row in support)) for i in range(3)]
    if mode=='r':
        center,t,u=record
        ty=dict(zip(keys[1],t,strict=True))
        tz=dict(zip(keys[2],u,strict=True))
        wts={(a,b,c):ty[b]*tz[c] for a,b,c in support}
        total={a:0 for a in keys[0]}
        for (a,_,_),w in wts.items():
            total[a]+=w
        marg={a:(Q(comb(n//2,a)*comb(n//2,x[0]-a),comb(n,x[0])) if x else Q(comb(n,a),1<<n)) for a in keys[0]}
        assert sum(marg.values())==1
        P={w:marg[w[0]]*Q(v,total[w[0]]) for w,v in wts.items()}
        assert sum(P.values())==1
        p={w:D(m.numerator)/m.denominator for w,m in P.items()}
        penalty=0
    else:
        center=0 if mode=='w' else record[0]
        masses,f=record[-2:]
        buf=iter(f)
        factors=[{v:next(buf) for v in ks} for ks in keys]
        assert next(buf,None) is None
        P=dict(zip(support,masses,strict=True))
        p={w:D(a)/sum(masses) for w,a in P.items() if a}
        Z={e:factors[0][e[0]]*factors[1][e[1]]*factors[2][e[2]] for e in support}
        z=sum(Z.values())
        penalty=sum(val*lg(val*z/Z[e]) for e,val in p.items())
        assert penalty>=-eps
    marg=[dict.fromkeys(ks,D(0)) for ks in keys]
    for w,val in p.items():
        for table,letter in zip(marg,w): table[letter]+=val
    hs=[ent(h.values()) for h in marg]
    return center,p,hs,penalty

def read(name):return json.loads(Path(__file__).with_name('rates-'+name+'.json').read_text('ascii'))
def canon(mode,x):
    a,b,c=x
    if mode=='w': return tuple(sorted(x,reverse=True))
    if mode=='r': return a,min(b,c),max(b,c)
    return min(a,b),max(a,b),c
def base(mode,x,q,w):
    i,j,k=x;n=sum(x)
    if mode=='w':return (w*lg(comb(n,j))/3,)
    if mode=='r':
        if not i:return D(0),lg(comb(n,j))
        a=lg(comb(n,i))
        return a,D('.75')*a
    # Evaluation vectors (p1,p2,p3) = (3/4,3/4,3/4), (1/2,1/2,1), (1,1,0).
    h=(lg(comb(n,j)) if i==0 else 0)+(i+j)*lg(q)
    z=lg(comb(n,i)) if i and not k else D(0)
    return D('.75')*(h+z),D('.5')*h+z,h

def node(mode,x,n,rec,V,w):
    d,p,hs,loss=data(mode,x,n,rec)
    if mode=='w':
        multipliers=[(w/3,)*3]
    elif mode=='a':
        multipliers=[(D('.75'),)*3,(D('.5'),D('.5'),1),(1,1,0)]
    else:
        multipliers=[(0,1,1),(1,D('.75'),D('.75'))]
    v=[]
    for position,price in enumerate(multipliers):
        value=hs[d]-loss-sum((hs[d]-hs[i])*(1-price[i]) for i in range(3) if i!=d)
        for y,prob in p.items():
            subtotal=V[canon(mode,y)][position]
            if x:
                z=tuple(a-b for a,b in zip(x,y))
                subtotal+=V[canon(mode,z)][position]
            value+=prob*subtotal
        v.append(value)
    if mode=='r':
        assert abs(v[0]-(lg(comb(n,x[0])) if x else n))<eps
    return tuple(v)

def run(mode,rec,max_n,w=0,q=1):
    V={}
    outputs={}
    for t in range(max_n.bit_length()):
        n=2**t
        for row in cells(n,()):
            if row!=canon(mode,row):continue
            V[row]=(node(mode,row,n,rec.pop(','.join(map(str,row))),V,w) if all(row) else base(mode,row,q,w))
        key=str(-n)+((','+str(q)) if mode=='a' else '')
        if key not in rec:continue
        root=node(mode,(),n,rec.pop(key),V,w)
        if mode=='w':
            ans=root[0]/n/w
        elif mode=='r':
            ans=(root[1]-D('.75')*root[0])*2/n
        else:
            m,f,t=root
            a=3*(t+2*f)-8*m
            b=(t-a)/2
            c=f-b-a
            assert abs(m-(a+D('1.5')*b+D('.75')*c))<eps
            print('A,B,C',','.join(format(x,'.16f') for x in (a,b,c)))
            l,h=D(0),D(2)
            for _ in range(120):
                v=(h+l)/2
                long,short=max(v*n-b,D(0)),max(v*n-c,D(0))
                need=2*long if short*2<=long else long+short+long**2/4/short
                if need<a:l=v
                else:h=v
            ans=l
        outputs[n]=ans
        print(mode, q if mode=='a' else w, n, format(ans,'.22f'),flush=True)
    assert not rec
    return outputs[max_n]

if __name__=='__main__':
    inputs=read('w')
    for w,n,v in [('2250000',64,'0.435153974502961'),('2371339',32,'0.427125845204385')]:
        assert abs(run('w',inputs[w],n,D(w)/10**6)-D(v))<D('3e-15')
    inputs=read('a')
    for n,q,v in [(16,2,'.694248962315314'),(8,3,'.871975492702630'),(4,2,'.693211857853244'),(4,3,'.871957147867237')]:
        assert abs(run('a',inputs[f'{n},{q}'],n,q=q)-D(v))<D('3e-15')
    assert abs(run('r',read('r'),64)-D('.424781036058631'))<D('3e-15')
    print("decimal replay passed")
