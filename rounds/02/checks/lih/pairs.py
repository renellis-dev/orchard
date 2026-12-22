"""A finite library theorem, NOT an exhaustive search over all independent sets.
All computations use only exact integer set operations. 0-based group labels.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import *
from itertools import combinations
from functools import reduce

# Weight total 37. In every palette group at most 2 units.
dual={269:2,169:1,462:2,232:2,144:2,450:1,190:2,116:2,484:1,132:1,
      573:2,476:1,463:1,425:1,2:2,45:2,152:2,135:1,571:1,380:2,
      133:1,139:1,428:1,330:1,239:2}

def core(words):
    # Identify 256 core terms without a multiplication table.
    # JW gamma_{2i}, gamma_{2i+1} are Z...ZX or Z...ZY on wire i.
    ix={w:i for i,w in enumerate(words)}
    def gen(k):return 'Z'*(k//2)+'XY'[k%2]+'I'*(11-k//2)
    def multiply(s,t):
        return ''.join('IXZY'['IXZY'.index(x)^'IXZY'.index(y)]for x,y in zip(s,t))
    count=[]
    for j in product((0,1,2,5),repeat=4):
        v=reduce(multiply,(gen(4*a+i)for i,a in enumerate(j)))
        count.append(ix[v])
    assert len(set(count))==256
    return mask(count)

def tiles(gg,core):
    # Exact covers of 256 by named 16-sets. Equal core supports do not
    # identify a group label without checking the other entries.
    z=[x&core for x in gg]
    assert all(x.bit_count()==16 for x in z)
    A={i:sum(1<<j for j,v in enumerate(z)if v>>i&1)for i in bits(core)}
    masks=[sum(1<<j for j,u in enumerate(z)if not u&x)for x in z]
    def rec(rem,av):
        if not rem:yield ();return
        v=min((A[i]&av for i in bits(rem)),key=int.bit_count)
        for j in bits(v):
            for h in rec(rem^z[j],av&masks[j]):yield(j,)+h
    return sorted(tuple(sorted(t))for t in rec(core,(1<<len(z))-1))

def verify():
    T,B,F,hi,pairs=local()
    words=sorted(load(source))
    C=core(words)
    assert not C&T
    G=sum(F,[])
    heights=[sum(dual.get(i,0) for i in bits(q))for q in G]
    assert max(heights)==2 and sum(dual.values())==37 and min(dual.values())>0
    found=tiles(G,C)
    asserted=sorted(tuple(sorted([16*p+i for i in range(16)if i!=8]+[16*q+8]))
                      for p in range(3)for q in range(3))
    assert found==asserted
    for h in [8,24,40]:assert not G[h]&T
    for col in found:
        assert reduce(or_,(G[j] for j in col))&T in B
    pairs=[]
    for i,j in combinations(range(3),2):
        cand=[]
        for u,v in product(bits(B[i]),bits(B[j])):
            A=[l for l,t in enumerate(G)if t>>u&1];Z=[l for l,t in enumerate(G)if t>>v&1]
            cross=[list(bits(C&G[l]&G[g])) for l,g in product(A,Z)]
            if all(cross):cand.append(dict(i=i,j=j,u=u,v=v,first=A,second=Z,overlaps=cross))
        assert cand
        pairs.append(cand[0])
    # A matching construction: one 16-palette plus T on both coordinates.
    assert reduce(or_,G[:16])|T==(1<<630)-1
    return dict(weights=[[i,v]for i,v in dual.items()],sums=heights,core=list(bits(C)),
                tiles=found,cross=pairs,restricted_min=17**2)

if __name__=='__main__':
    out=verify()
    if (here/'input').is_dir():assert json.loads(json.dumps(out))==load(R/'pairs.json')
    else:dump(R/'pairs.json',out)
    print('PASS dual, nine tilings, all three conflicts',out['cross'])
