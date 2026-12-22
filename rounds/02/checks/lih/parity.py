"""A small certificate for an n-independent factor. Only raw Pauli letters.
This does not by itself prove the n-dimensional parity lemma.
"""
from pathlib import Path
from itertools import combinations,product
from collections import Counter
from fractions import Fraction as F
import json,hashlib,sys,math
if not __debug__:raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent
if (here/'input').is_dir():
    source=here.parents[3]/'cases/lih/lih_jw.json';R=here/'input'
else:
    sys.path.insert(0,str(here.parent))
    from common import M,r,dump
    source=M/'quantum/zenodo-23202274/lih_jw.json'
    R=r/'lih/powers'
def load(path):return json.loads(path.read_bytes())
def local():
    assert hashlib.sha256(source.read_bytes()).hexdigest()=='86da70308552850a56045fdae64003b3760980d8b365056306802e18f9999d6f'
    W=sorted(load(source))
    assert len(W)==630 and all(len(s)==12 and set(s)<=set('IXYZ')for s in W)
    layers=load(R/'layers.json')['lists']
    assert list(map(len,layers))==[4,14,14]
    sets=[];counts=[];calls=0
    for layer in layers:
        U=set()
        for G in layer:
            assert G==sorted(set(G))and 0<=min(G)<=max(G)<630
            for i,j in combinations(G,2):
                assert sum(a!=b and 'I'not in(a,b)for a,b in zip(W[i],W[j]))%2==0
                calls+=1
            U.update(G)
        sets.append(U);counts.append(len(U))
    for G,H in combinations(sets,2):assert G|H==set(range(630))
    n=[630-len(G) for G in sets]
    assert sum(n)+len(set.intersection(*sets))==630
    return dict(sizes=[list(map(len,y))for y in layers],covers=counts,
                missing=n,three=630-sum(n),checks=calls)

def family(n,edges):
    # Kuang-Wang. Digit 0 is costly only in its combinatorial role here,
    # not numerically: layer 0 has four entries; layers 1 and 2 have 14.
    adj=[0]*n
    for i,j in edges:
        adj[i]|=1<<j;adj[j]|=1<<i
    for s in range(1<<n):
        row=tuple(0 if s>>j&1 else (1 if (s&v).bit_count()%2 else 2)for j,v in enumerate(adj))
        if not any(s>>j&1 and (v&s).bit_count()%2 for j,v in enumerate(adj)):yield row
def test(n):
    pairs=list(combinations(range(n),2))
    total=0;best=0;graphs=1<<len(pairs)
    # All graphs through n=5, exhaustive verification of every forbidden word.
    labels=list(product(range(3),repeat=n))
    hit=[sum(1<<i for i,q in enumerate(labels)if all(u!=z for u,z in zip(w,q)))for w in labels]
    coding=dict(zip(labels,hit));weights={q:4**q.count(0)*14**(n-q.count(0))for q in labels}
    for h in range(graphs):
        seen=0;cost=0
        for v in family(n,[e for i,e in enumerate(pairs)if h>>i&1]):
            seen|=coding[v];cost+=weights[v]
        assert seen==(1<<len(labels))-1
        total+=cost
        if not best or cost<best:best=cost
    assert total==graphs*(2*16**n-14**n)
    return [n,graphs,total//graphs,best]
def run():
    ans=local();ans.update(graphs=[test(n)for n in range(1,6)])
    return ans
if __name__=='__main__':
    x=run()
    if (here/'input').is_dir():assert load(R/'kw.json')==x
    else:dump(R/'kw.json',x)
    print('PASS',x)
