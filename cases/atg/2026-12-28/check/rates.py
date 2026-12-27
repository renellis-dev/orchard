"""Check lower bounds for converting W and square-zero algebras to matrix multiplication. No optimizer.
Use Python 3.10+ with assertions enabled. Read the paper for the analytic lemma.
"""
from functools import lru_cache
from math import comb
from pathlib import Path
import json
if not __debug__:
    raise RuntimeError("assertions must be enabled")
BITS, PAD = 58, 128
U, D = 1 << BITS, 1 << PAD

def fraction(y):
    """Input floor(D*t) for 1 <= t < 2. Output <= U log_2(t)."""
    assert D <= y < 2*D
    word = 0
    for _ in range(BITS):
        y = (y*y) >> PAD
        word *= 2
        if y >= 2*D:
            y //= 2
            word += 1
    return word

@lru_cache(None)
def lower(x):
    assert x > 0
    e = x.bit_length()-1
    return e*U + fraction((x*D) >> e)

@lru_cache(None)
def upper(x):
    assert x > 0
    e = x.bit_length()
    if (1 << (e-1)) == x:
        return (e-1)*U
    return e*U - fraction((D << e)//x)

def weighted_upper(x):
    return 0 if not x else x * upper(x)

def support(n, caps=()):
    for i in range(n+1):
        for j in range(n+1-i):
            a = i,j,n-i-j
            if all(b <= c for b,c in zip(a,caps)):
                yield a

def decimal_down(a,b,places=15):
    q,r = divmod(a,b)
    s = r*(10**places)//b
    return str(q)+'.'+str(s).zfill(places)

def terms(n,x,cert):
    triples = list(support(n//2 if x else n,x))
    mass, factors = cert
    assert len(mass) == len(triples)
    assert all(type(w) is int and w >= 0 for w in mass)
    assert all(type(f) is int and f > 0 for f in factors)
    f, sums, start = [], [], 0
    for j in range(3):
        keys = sorted({a[j] for a in triples})
        end = start + len(keys)
        f.append(dict(zip(keys,factors[start:end],strict=True)))
        sums.append(dict.fromkeys(keys,0))
        start = end
    assert start == len(factors)
    S = sum(mass)
    assert S > 0
    z = 0
    for a,w in zip(triples,mass,strict=True):
        i,j,k = a
        z += f[0][i]*f[1][j]*f[2][k]
        for d in range(3):
            sums[d][a[d]] += w
    main = S*lower(S)
    lo = [main - sum(weighted_upper(y) for y in s.values()) for s in sums]
    hi = [S*upper(S) - sum(y*lower(y) for y in s.values() if y) for s in sums]
    kl = sum(map(weighted_upper,mass))-main+S*upper(z)
    kl -= sum(y*lower(a[k]) for a,s in zip(f,sums) for k,y in s.items())
    assert kl >= 0
    return list(zip(triples,mass)), S, lo, hi, kl

def ws(n,x,cert,v,w):
    data,S,lo,_,kl = terms(n,x,cert)
    reward = 0
    for y,a in data:
        reward += a*v[tuple(sorted(y,reverse=True))]
        if x:
            reward += a*v[tuple(sorted((i-j for i,j in zip(x,y)),reverse=True))]
    # W units: w / 10^6 times the rate. First coordinate is the chosen center.
    m = 3000000
    val = m*(reward-kl) + (m-w)*sum(lo) + (3*w-2*m)*lo[0]
    return val//(m*S)

def check_w(w,certs,goals):
    v, n, size = {}, 1, 0
    while n <= max(goals):
        for x in support(n):
            i,j,k = x
            if not i >= j >= k:
                continue
            if k == 0:
                v[x] = w*lower(comb(n,j))//3000000
            else:
                part = certs.pop(','.join(map(str,x)))
                v[x] = ws(n,x,part,v,w)
                size += len(part[0])
        if n in goals:
            gain = ws(n,(),certs.pop(str(-n)),v,w)
            goal = goals[n]
            num,den = gain*1000000,U*n*w
            assert num*10**len(goal) > den*int(goal)
            print('W',decimal_down(w,1000000,6),'n=',n,'score >=',decimal_down(gain,U),
                  'rate >=',decimal_down(num,den),'internal entries',size)
        n *= 2
    assert not certs

def little_w():
    # Four cells in a 2+2 split, then 15 at the root. No external data.
    w = 2250000
    v = {(2,0,0):0,(1,1,0):3*U//4}
    a,b = 41,59
    v[2,1,1] = ws(4,(2,1,1),[[a,b,b,a],[a,b,a,1,1,1,1]],v,w)
    for i in range(3):
        v[4-i,i,0] = 3*lower(comb(4,i))//4
    f = [32,31,26,22,19]
    g = [14,31,22,7,1]
    cells = [f[i]*g[j]*g[k] for i,j,k in support(4)]
    assert sum(cells) == 142454
    gain = ws(4,(),[cells,f+g+g],v,w)
    assert gain*10**8 > 43111061*9*U
    print('19-cell example, rate >=',decimal_down(gain,9*U))

def pairid(x):
    i,j,k = x
    return (i,j,k) if i<=j else (j,i,k)

def aq_node(n,x,cert,v):
    c,*part = cert
    assert type(c) is int and 0 <= c <= 2
    data,S,lo,hi,kl = terms(n,x,part)
    # (A,B,C) stands for A + B*(p1+p2) + C*p3 after averaging X,Y.
    inc = [sum(lo)-2*hi[c]-kl, lo[c]-(hi[0]+hi[1]+1)//2, lo[c]-hi[2]]
    for y,a in data:
        if not a:
            continue
        child = [v[pairid(y)]]
        if x:
            child.append(v[pairid(tuple(i-j for i,j in zip(x,y)))])
        for part in child:
            for j in range(3):
                inc[j] += a*part[j]
    return tuple(k//S for k in inc)

def rect_ok(A,b,c):
    assert A >= 0
    b,c = max(b,0),max(c,0)
    if 2*c <= b:
        return A >= 2*b
    # omega(b,b,c) = b + c + b^2/(4c).
    return 4*c*A >= (b+2*c)**2

def check_aq(n,q,certs,goal):
    v = {}
    for t in range(n.bit_length()):
        m = 1 << t
        for x in support(m):
            i,j,k = x
            if i > j:
                continue
            color = (i+j)*lower(q)
            if not i:
                v[x] = 0,(lower(comb(m,j))+color)//2,0
            elif not k:
                v[x] = 0,color//2,lower(comb(m,i))
            else:
                v[x] = aq_node(m,x,certs.pop(','.join(map(str,x))),v)
    A,B,C = aq_node(n,(),certs.pop(str(-n)+','+str(q)),v)
    assert not certs
    lo,hi = 0,2*n*U
    while lo+1 < hi:
        mid = (lo+hi)//2
        if rect_ok(A,mid-B,mid-C):
            lo = mid
        else:
            hi = mid
    assert lo*10**len(goal) > int(goal)*n*U
    print('A'+str(q),'n=',n,'A,B,C integers',A,B,C,'rate >=',decimal_down(lo,n*U))

def read(tag):
    return json.loads(Path(__file__).with_name('rates-'+tag+'.json').read_text('ascii'))

if __name__ == '__main__':
    little_w()
    w = read('w')
    check_w(2250000,w.pop('2250000'),{4:'43112016',8:'43400832',16:'43489468',32:'43510155',64:'43515397'})
    check_w(2371339,w.pop('2371339'),{4:'42156248',8:'42560486',16:'42687696',32:'42712584'})
    assert not w
    a = read('a')
    for n,q,goal in [(4,2,'69321185'),(16,2,'69424896'),(4,3,'87195714'),(8,3,'87197549')]:
        check_aq(n,q,a.pop(str(n)+','+str(q)),goal)
    assert not a
    print('W and square-zero rate certificates passed')
