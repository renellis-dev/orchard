"""Two-row support certificates over F_2. Pure Python, no external data.

Represent a binary matrix by its columns, each an integer bit mask.
Scan the slice positions from high to low. A different calculation, using
all coordinate flags of the output and all row bases, directly extracts
the maximal triples and tests their two-row marginal feasibility.
"""
from itertools import permutations, combinations
from functools import lru_cache
from collections import Counter

def span(vec):
    S={0}
    for v in vec:S.update([a^v for a in S])
    return S

@lru_cache(None)
def bases(m):
    return tuple(x for x in permutations(range(1,1<<m),m) if len(span(x))==1<<m)

@lru_cache(None)
def leading(m):
    # All possibilities for the highest nonzero output coordinate of each
    # output vector. Full support below the leading coordinate is irrelevant.
    ans=set()
    for x in bases(m):
        y=[0]*(1<<m)
        for r in range(1,1<<m):
            a=0
            for i,z in enumerate(x):
                if r>>i&1:a^=z
            y[a]=r.bit_length()
        ans.add(tuple(y))
    size=1
    for i in range(1,m+1):size*=(1<<i)-1
    assert len(ans)==size
    return sorted(ans)

def canonical(m,p):
    # Reduced column echelon: the first independent vectors in scan order
    # are the successive coordinate units; earlier dependent ones arbitrary
    # in the span of earlier pivots. Unique modulo output basis changes.
    def gen(prefix,r):
        spots=2*p-len(prefix)
        if spots==0:
            if r==m:yield tuple(prefix)
            return
        if r+spots>m:
            for z in range(1<<r):yield from gen(prefix+[z],r)
        if r<m:yield from gen(prefix+[1<<r],r+1)
    yield from gen([],0)

def rows(x):
    return [x[::2],x[1::2],tuple(a^b for a,b in zip(x[::2],x[1::2]))]
def row_rank(x):
    return min(len(span(a)).bit_length()-1 for a in rows(x))

def prescription(x):
    u=0; kernels=Counter(); S={0}
    for a,b in zip(x[::2],x[1::2]):
        new=S | {s^a for s in S} | {s^b for s in S} | {s^a^b for s in S}
        if len(new)==2*len(S):
            z=[i for i,w in enumerate((a,b,a^b)) if w in S]
            assert len(z)==1
            kernels[z[0]]+=1
        if len(new)==4*len(S):u+=1
        S=new
    return u+max(kernels.values(),default=0)

def direct(x,m):
    # Independent of the rank-increment prescription. For each choice
    # enumerate *the actual maximal triples* by their two input indices.
    # A column j contributes iff it is the highest coefficient of its cell
    # and strictly above the highest coefficients of all dominating cells.
    best=0; maxmin=0; cap=(m+1)//2
    for L in leading(m):
        profiles=[[L[a] for a in row] for row in rows(x)]
        for high,low in permutations(profiles,2):
            mh=ml=H=B=0
            for a,b in zip(high,low):
                if a>mh:
                    mh=a
                    H|=1<<(a-1)
                if b>ml and b>mh:B|=1<<(b-1)
                if b>ml:ml=b
            score=min(H.bit_count(),B.bit_count(),cap)
            maxmin=max(maxmin,score)
            if (H|B)==(1<<m)-1:
                # Hall capacities for two rows. For odd m a shared
                # column can split between both rows.
                best=max(best,score)
    return best,maxmin

def change_slices(x,seq):
    def lin(row,z):
        v=0
        for i,a in enumerate(row):
            if z>>i&1:v^=a
        return v
    return tuple(lin(row,z) for z in seq for row in (x[::2],x[1::2]))

def check_two_rows():
    good=bad=small=total=0
    for m in (1,2,3,4):
        count=0
        for x in canonical(m,3):
            count+=1; r=row_rank(x)
            if not r:continue
            total+=1
            b=prescription(x)
            cap=(m+1)//2; a=min(b,r,cap)
            assert direct(x,m)==(a,a),(m,x,r,b,direct(x,m))
            if b<min(r,cap):
                bad+=1
                assert any(prescription(change_slices(x,seq))>=cap for seq in bases(3))
            else:good+=1
            if r<cap:small+=1
        assert count==[0,63,651,1395,651][m]
    print('H  reduced two-row maps',total,'fixed flag optimal',good,'strict loss',bad,
          'unbalanced free case',small)
    assert total==good+bad and bad>0

def flag(v):
    a,b,c=v
    return a,tuple(sorted((a,b,a^b)))

def check_cover():
    plan=((1,2,4),(1,2,5),(1,3,6),(3,5,7),(4,6,7))
    counts=Counter()
    flags={flag(v) for v in bases(3)}
    assert len(flags)==21
    for w in plan:
        assert w in bases(3)
        marked={flag(v) for v in permutations(w)}
        assert len(marked)==6
        counts.update(marked)
        # In coordinates of this particular basis (3).
        coords={x*w[0]^y*w[1]^z*w[2]:x+2*y+4*z
                for x in (0,1) for y in (0,1) for z in (0,1)}
        for v in bases(3):
            x=change_slices((1,0,0,2,4,4),tuple(coords[a] for a in v))
            a=min(2,prescription(x))
            assert rcheck(x,a)
            assert (a==1)==(flag(v) in marked)
    assert set(counts)==flags and Counter(counts.values())=={1:13,2:7,3:1}
    # Square both sides of 1+sqrt(126)<sqrt(150) twice.
    assert 4*126 < (150-127)**2 and 150-127>0
    print('H  ordered bases',len(bases(3)),'flags',len(flags),
          'covered with multiplicities',sorted(Counter(counts.values()).items()))

def rcheck(x,a):
    return row_rank(x)==2 and direct(x,3)==(a,a)
def run():
    if not __debug__:raise RuntimeError('Run without -O')
    check_two_rows()
    check_cover()
    print('All ordered-flag checks passed.')

if __name__=='__main__':
    run()
