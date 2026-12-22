"""Exhaust small tables independently of the analytic optimizer."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import bounds as b
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations_with_replacement
from math import comb
import json
def exhaust(k,n):
    sets=defaultdict(set);cases=0
    for z in combinations_with_replacement(range(k*k),n):
        R=[0]*k;C=[0]*k
        d=0
        for j in z:
            x,y=divmod(j,k)
            d+=x==y
            R[x]+=1;C[y]+=1
        score=sum(R[i]*C[i]for i in range(k))
        sets[d].add(score);cases+=1
    assert cases==comb(k*k+n-1,n)
    holes=0
    for d in range(n):
        lo,hi=b.int_dots(k,n,d)
        assert (lo,hi)==(min(sets[d]),max(sets[d]))
        holes+=(hi-lo+1)-len(sets[d])
        for t,h in enumerate(['lower','upper']):
            X=b.integer_witness(k,n,d,h)
            assert b.calc(X)[-1]==b.int_bounds(k,n,d)[t]
            B=b.witness(k,F(d,n),h)
            assert b.calc(B)[-1]==b.kappa_bounds(k,F(d,n))[t]
        aa,bb=b.kappa_bounds(k,F(d,n))
        l,u=b.int_bounds(k,n,d)
        assert aa<=l<=u<=bb
        for s in sets[d]:
            kap=F(n*d-s,n*n-s)
            assert list(b.possible_counts(k,n,F(d,n),F(d,n),kap,kap))==[(d,s,s)]
        if d>0:
            assert aa>=b.kappa_bounds(k,F(d-1,n))[0] and bb>=b.kappa_bounds(k,F(d-1,n))[1]
    return dict(k=k,n=n,count=cases,inactive_gaps=holes)
def run():
    alltests=[exhaust(k,n)for k,limit in [(2,24),(3,12),(4,6),(5,4)]for n in range(1,limit+1)]
    # A second verification of the discrete envelope for large counts using a supporting price.
    import random
    rng=random.Random(123480)
    for i in range(2500):
        n=1+rng.randrange(10**(1+i%14));d=rng.randrange(n);k=rng.randint(2,53)
        a=b.distribute(k,d,n-d);y=[n-d]*2+[0]*(k-2)
        t=min(2*v+1+w for v,w in zip(a,y))
        assert all(2*v-1+w<=t for v,w in zip(a,y)if v)
        # min_j>=0 j^2-h*j = -floor(max(0,h)^2/4)
        lo=t*d-2*(max(0,t-n+d)**2//4)-(k-2)*(t*t//4)
        assert (lo,(n*n+d*d)//2)==b.int_dots(k,n,d)
        p=F(d,n)
        for opt in ['upper','lower']:b.witness(k,p,opt)
    assert not b.box(4,*b.cell('90.0%'),*b.cell('0.88'))
    assert b.box(4,*b.cell('90.0%'),*b.cell('0.86'))
    return dict(tables=sum(x['count']for x in alltests),large=2500,per_case=alltests)
if __name__=='__main__':
    out=run()
    dest=Path(__file__).resolve().parent/'logs'/'bounds.json'
    if dest.is_file():
        assert out==json.loads(dest.read_text(encoding="utf8"))
        print('PASS',out['tables'],'integer tables,',out['large'],'additional tests')
    else:print(json.dumps(out))
