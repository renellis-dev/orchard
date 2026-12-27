"""All nonzero binary four-party arrays, tested as tensors over Q.
The determinant test uses projective roots over the algebraic closure.
"""
from itertools import combinations
from collections import Counter
from math import isqrt
from finite import rank

sites = range(4)
pairs = list(combinations(sites, 2))
def pair_col_indices(a,b):
    rest = [i for i in sites if i not in (a,b)]
    u,v = rest
    return [tuple((x<<a)+(y<<b)+z for x,y in ((0,0),(0,1),(1,0),(1,1)))
            for z in (0,1<<u,1<<v,(1<<u)+(1<<v))]
indices = {p:pair_col_indices(*p) for p in pairs}
single = [[z for z in range(16) if not z & (1<<i)] for i in sites]
def matrices(t):
    return {p:[tuple(t[i] for i in col) for col in ix] for p,ix in indices.items()}

def det(x): return x[0]*x[3]-x[1]*x[2]
def pencil_type(cols):
    a = next(row for row in cols if any(row))
    b = next(row for row in cols if rank([a,row])==2)
    mid = det(tuple(x+y for x,y in zip(a,b))) - det(a) - det(b)
    assert (det(a),mid,det(b)) != (0,0,0)
    disc = mid**2 - 4*det(a)*det(b)
    return 'W' if disc==0 else 'diagonal', disc

def classify(t,check_all=False):
    active = [i for i,X in enumerate(single) if rank((
        [t[j] for j in X],[t[j+(1<<i)] for j in X]))==2]
    assert len(active)!=1
    if len(active)<3:
        return ('pure' if not active else 'matrix', len(active)),set()
    mat = matrices(t)
    # Each pair versus its complement gives the same matrix rank.
    prim = {p:rank(mat[p]) for p in pairs if 0 in p}
    ranks = {p:prim[p if 0 in p else tuple(i for i in sites if i not in p)]
             for p in pairs}
    if check_all: assert ranks=={p:rank(mat[p]) for p in pairs}
    stars=[i for i in active if all(ranks[p]<=2 for p in pairs if i in p)]
    if not stars:
        return ('excluded',len(active)),set()
    assert max(ranks.values())<=2
    results=[pencil_type(mat[p]) for p in combinations(active,2)]
    assert all(ranks[p]==2 for p in combinations(active,2))
    kinds={k for k,d in results}
    assert len(kinds)==1
    # Rational projective roots may fail to split.  Classify the square
    # class of every nonzero discriminant independently of the chosen basis.
    for _,d in results:
        r = d*results[0][1]
        assert r>=0 and isqrt(r)**2==r
    return (results[0][0],len(active)),{d for _,d in results}

def run():
    if not __debug__: raise RuntimeError('Run without -O')
    counts=Counter()
    nonsplit=0
    for mask in range(1,65536):
        t=tuple((mask>>i)&1 for i in range(16))
        key,discs=classify(t,check_all=(mask%89==0))
        counts[key]+=1
        nonsplit+=int(any(d<0 or isqrt(d)**2!=d for d in discs))
    assert sum(counts.values())==65535
    # The trace of (x0 + i x1) at each of the four sites is not a sum of
    # two conjugate rank-one terms defined individually over Q.
    tr=tuple((2,0,-2,0,2)[i.bit_count()] for i in range(16))
    name,discs=classify(tr,True)
    assert name==('diagonal',4) and all(d<0 for d in discs)
    print('A  nonsplit trace tensor',name,sorted(discs))
    W=tuple(int(i.bit_count()==1) for i in range(16))
    D=tuple(int(i in (0,15)) for i in range(16))
    two_wires=tuple(int(i in (0,3,12,15)) for i in range(16))
    assert classify(W,True)[0]==('W',4)
    assert classify(D,True)[0]==('diagonal',4)
    assert classify(two_wires,True)[0]==('excluded',4)
    print('A  complete binary four-site enumeration over Q')
    for k,n in sorted(counts.items()): print('  ',k,n)
    print('A  total',sum(counts.values()),'nonsplit tests in enumeration',nonsplit)
    print('All pencil checks passed.')

if __name__=='__main__':
    run()
