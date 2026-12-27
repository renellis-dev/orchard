"""Exact entropy certificates for an interval of rectangular shapes from W."""
from math import comb, lcm
from rates import U,lower,upper,weighted_upper,decimal_down,read,support

def mark(x):
    i,j,k=x
    return i,min(j,k),max(j,k)

def node(n,x,cert,v):
    c,f,g=cert
    assert type(c) is int and 0<=c<=2
    assert all(type(k) is int and k>0 for k in f+g)
    m=n//2 if x else n
    t=list(support(m,x))
    dims=[{w[d] for w in t} for d in range(3)]
    f=dict(zip(sorted(dims[1]),f,strict=True))
    g=dict(zip(sorted(dims[2]),g,strict=True))
    z=dict.fromkeys(dims[0],0)
    for a,b,d in t:
        z[a]+=f[b]*g[d]
    # Fix the first marginal with no numerical tolerance.
    r={a:comb(x[0],a)*comb(n-x[0],m-a) if x else comb(n,a) for a in z}
    assert sum(r.values()) == (comb(n,m) if x else 2**n)
    L=lcm(*z.values())
    marginal=[dict.fromkeys(labels,0) for labels in dims]
    reward=0
    for w in t:
        a,b,d=w
        mult=r[a]*(L//z[a])*f[b]*g[d]
        reward+=mult*v[mark(w)]
        if x:
            reward+=mult*v[mark(tuple(i-j for i,j in zip(x,w)))]
        for key,h in zip(w,marginal):
            h[key]+=mult
    assert all(marginal[0][a]==L*r[a] for a in z)
    S=sum(r.values())*L
    low=[S*lower(S)-sum(weighted_upper(k) for k in h.values()) for h in marginal]
    high_x=S*upper(S)-sum(k*lower(k) for k in marginal[0].values())
    return (4*reward+low[1]+low[2]+2*low[c]-3*high_x)//(4*S)

def check():
    v={}
    certs=read('r')
    targets=['31127812','39475692','41614949','42194286','42358967','42437053','42478103']
    for level,goal in enumerate(targets):
        n=1<<level
        for x in support(n):
            i,j,k=x
            if j>k:
                continue
            if not i:
                v[x]=lower(comb(n,j))
            elif not j:
                v[x]=0
            else:
                v[x]=node(n,x,certs.pop(','.join(map(str,x))),v)
        v0=node(n,(),certs.pop(str(-n)),v)
        print('n=',n,'k >=',decimal_down(2*v0,n*U))
        assert 2*v0*10**len(goal)>int(goal)*n*U
    assert not certs
    print('X-marginals exact; rectangular certificates passed')
if __name__=='__main__':
    check()
