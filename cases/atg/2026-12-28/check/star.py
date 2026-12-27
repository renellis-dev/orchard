"""Exhaust the five-site binary star test of note A over Q.

A full array is a 32-bit integer, bit index x0 + 2*x1 + ... + 16*x4.
We enumerate exactly the arrays having rank at most two at 01|234.
Any array satisfying the star hypothesis at site 0 passes this first cut.
"""
from itertools import combinations,product
from math import comb
from finite import rank

def spans():
    vec=[tuple(i>>k & 1 for k in range(4)) for i in range(16)]
    # Distinct nonzero binary columns are linearly independent in pairs.
    planes={tuple(z for z in range(16) if rank([vec[x],vec[y],vec[z]])<=2)
            for x,y in combinations(range(1,16),2)}
    assert all(3<=len(b)<=4 and b[0]==0 for b in planes)
    assert sum(comb(len(b)-1,2) for b in planes)==comb(15,2)
    small=bytearray(65536)
    for b in planes:
        for n in range(len(b)+1):
            for u in combinations(b,n):
                small[sum(1<<i for i in u)]=1
    return sorted(planes),small

def seeds(planes):
    # Maximal column rank 1.  Include no zero array.
    for x in range(1,16):
        for a in range(1,256):
            yield x*sum(1<<(4*j) for j in range(8) if a>>j & 1)
    # Maximal column rank 2. Each such array chooses a unique plane.
    for b in planes:
        for c in product(b,repeat=8):
            if len(set(c).difference((0,)))>=2:
                yield sum(w<<(4*j) for j,w in enumerate(c))

def cols(a,b,N):
    return [tuple(z|i for i in (0,1<<a,1<<b,(1<<a)|(1<<b)))
            for z in range(1<<N) if not (z>>a&1 or z>>b&1)]

def build(a,b):
    # Masks of the distinct 4-bit columns for each possible half-array.
    ix=cols(a,b,4)
    return [sum(1<<v for v in {((t>>i)&1)+((t>>j&1)<<1)+((t>>k&1)<<2)+((t>>m&1)<<3)
                             for i,j,k,m in ix}) for t in range(65536)]

def direct(t,a,b):
    return rank([[t>>i&1 for i in c] for c in cols(a,b,5)])

def run():
    if not __debug__:raise RuntimeError('Run without -O')
    planes,small=spans()
    expected=15*255+sum(len(b)**8-1-(len(b)-1)*255 for b in planes)
    tables={p:build(*p) for p in combinations(range(4),2)}
    def light(t,i,j):
        if j==4:
            # Swap bit 4 with a bit r distinct from i.
            r=3 if i<3 else 2
            mask=0xff00 if r==3 else 0xf0f0
            gap=16-(1<<r)
            diff=(t^(t>>gap))&mask
            t=t^diff^(diff<<gap)
            i,j=min(i,r),max(i,r)
        lookup=tables[i,j]
        return small[lookup[t&65535]|lookup[t>>16]]
    seen=active=inactive=bad_inactive=0
    for t in seeds(planes):
        seen+=1
        if seen%7777==1:
            for i,j in combinations(range(5),2):
                assert bool(light(t,i,j))==(direct(t,i,j)<=2)
            assert direct(t,0,1)<=2
        if not (light(t,0,2) and light(t,0,3) and light(t,0,4)): continue
        X=t&0x55555555; Y=(t>>1)&0x55555555
        result=all(light(t,i,j) for i,j in combinations(range(1,5),2))
        if X and Y and X!=Y:
            active+=1
            assert result, hex(t)
        else:
            inactive+=1
            bad_inactive+=not result
    assert seen==expected==1804575
    assert (active,inactive,bad_inactive)==(22426,196605,186984)
    # Negative control: pure site 0 times two independent wires 12 and 34.
    t=sum(1<<i for i in (0,6,24,30))
    assert all(direct(t,0,j)==2 for j in range(1,5)) and direct(t,1,3)==4
    print('A  five sites, planes',len(planes),'nonzero arrays passing first cut',seen)
    print('A  active centre passing star',active,'violations',0)
    print('A  inactive centre passing star',inactive,'violations',bad_inactive)
    print('All five-site checks passed.')

if __name__=='__main__':
    run()
