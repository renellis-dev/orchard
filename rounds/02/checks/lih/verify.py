"""Verify the three-copy OR (register-wise commutation) upper bound directly.
The original Pauli strings are the only physics input. No finite-geometry
code or assumptions about the one-copy optimum are required for this check.
"""
from pathlib import Path
from collections import Counter
from functools import reduce
from operator import or_
from itertools import combinations,product
import hashlib,sys,json
here=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Assertions required')
if (here/'input').is_dir():
    source=here.parents[3]/'cases/lih/lih_jw.json';R=here/'input'
else:
    sys.path.insert(0,str(here.parent))
    from common import M,r,dump
    source=M/'quantum/zenodo-23202274/lih_jw.json'
    R=r/'lih/powers'

def load(p):return json.loads(p.read_bytes())
def conflict(a,b):
    return sum(x!=y and x!='I' and y!='I' for x,y in zip(a,b,strict=True))%2
def mask(m):
    assert all(0<=j<630 for j in m) and len(m)==len(set(m))>0
    return sum(1<<i for i in m)
def bits(m):
    while m:
        b=m&-m;yield b.bit_length()-1;m^=b

def local():
    assert hashlib.sha256(source.read_bytes()).hexdigest()=='86da70308552850a56045fdae64003b3760980d8b365056306802e18f9999d6f'
    words=sorted(load(source));assert len(words)==len(set(words))==630
    assert all(len(x)==12 and set(x)<=set('IXYZ')for x in words)
    a=load(R/'families.json')
    T=mask(a['extra']);B=list(map(mask,a['blocks']))
    outside=((1<<630)-1)^T
    assert T.bit_count()==24 and all(x.bit_count()==8 for x in B) and reduce(or_,B)==T
    F=[[mask(x)for x in z]for z in a['families']]
    assert len(F)==len(B)==3 and all(len(z)==16 for z in F)
    pairs=0
    for Y in [T]+sum(F,[]):
        for i,j in combinations(bits(Y),2):
            assert not conflict(words[i],words[j]);pairs+=1
    for j,g in enumerate(F):
        assert reduce(or_,g)==outside|B[j]
        for u in bits(B[j]):
            assert sorted([int(i in a['high']) for i,t in enumerate(g)if (t>>u)&1])==[0,1]
    return T,B,F,a['high'],pairs

def triple(F,T,hi):
    # Index 48 represents T. Indices 16h+i represent group i in family h.
    for j in range(3):
        for i in range(16):
            x=[48]*3;x[j]=i;yield tuple(x)
        for i,k in product(range(16),repeat=2):
            x=[48]*3;x[j]=16+i;x[(j+1)%3]=16*(1+int(i in hi))+k;yield tuple(x)
    yield from product(range(32,48),repeat=3)

def run():
    T,B,F,hi,pairs=local()
    G=sum(F,[])+[T]
    boxes=list(triple(F,T,hi));assert len(boxes)==len(set(boxes))==4912
    # Each prefix pair holds an integer bit-vector of the covered final indices.
    A=[[0]*630 for _ in range(630)]
    steps=0;vol=0;inner=0
    for i,j,k in boxes:
        x,y,z=G[i],G[j],G[k]
        cols=list(bits(y));cells=x.bit_count()*len(cols)
        steps+=cells;vol+=cells*z.bit_count()
        inner+=(x&T).bit_count()*(y&T).bit_count()*(z&T).bit_count()
        for p in bits(x):
            arr=A[p]
            for q in cols:arr[q]|=z
    U=(1<<630)-1
    assert all(z==U for row in A for z in row)
    return dict(terms=630,boxes=len(boxes),covered=630**3,group_pairs=pairs,bitset_ors=steps,
                total_with_multiplicity=vol,inner_with_multiplicity=inner,blocks=B,counts=[len(F),len(F[0])])
if __name__=='__main__':
    got=run()
    if (here/'input').is_dir():assert got==load(R/'triple.json')
    else:dump(R/'triple.json',got)
    print('PASS', {k:v for k,v in got.items() if k!='blocks'})
