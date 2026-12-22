"""Three-layer obstruction and the two-coordinate product cost, independent of SAT.
Uses the two full-core representatives. For the proof of their completeness run
full17.py supplied with the separate load+full-core archive.
"""
from pathlib import Path
from itertools import combinations,combinations_with_replacement,product,permutations
from operator import or_
from functools import reduce
from collections import Counter
import math,json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import balance as b
import full17 as fc
from parity import load,source,R
if (here/'input').is_dir():f17=here/'logs/full17.json'
else:f17=R.parent/'full17-result.json'
def force(planes,extra):
 pc=[fc.physical(t)for t in planes];f=fc.physical(extra)
 assert len(pc)==17 and all(v.bit_count()==16 for v in pc)
 assert reduce(or_,pc)==b.core
 assert b.bitset(j for j in b.bits(b.core) if sum(v>>j&1 for v in pc)==2)==f
 S=[b.extend(q)&b.S for q in pc]+[b.extend(f)&b.S]
 W=[[fc.tags(t,j)for t in planes+[extra]]for j in [0,4]]
 cnt=Counter()
 def go(i,X,Y,ix,iy):
    if i==17:
        assert X&Y==f
        def common(L):
            return reduce(or_,(L[j]for j in ix),0)&reduce(or_,(L[j]for j in iy),0)&~L[-1]
        assert not common(S)
        missed=[]
        for D in W:
            H=common(D)
            missed.append(sum(1 for k in b.bits(H)if H>>fc.flip(k)&1))
        cnt[tuple(missed)]+=1
        return
    v=pc[i]
    if not X&v:go(i+1,X|v,Y,ix+[i],iy)
    if i and not Y&v:go(i+1,X,Y|v,ix,iy+[i])
 go(0,0,0,[],[])
 assert all(a<=2 and d<=2 for a,d in cnt)
 return [[*k,v]for k,v in sorted(cnt.items())]
def families(Y,fixed=False):
 pairs=[sum(1<<(4*j+t[j])for j in range(4))for t in fc.G]
 latin=[v for v in combinations(range(24),4)if reduce(or_,[pairs[i]for i in v])==65535]
 assert len(latin)==24
 for a,d in product(latin,repeat=2):
    if fixed and (a[0]or d[0]):continue
    for q in permutations(d):
        if fixed and q[0]:continue
        yield sum(Y[24*i+j]for i,j in zip(a,q))

def check_tiles(g,K):
 # Any completion using eight K or H and >=16 directed tags on each side?
 full=(1<<256)-1
 stats=[0,0]
 def rec(rem,opts,m,a,d):
    stats[0]+=1
    if min(a.bit_count(),d.bit_count())+3*m<16:return
    if len(opts)<m:return
    if min(b.reduce(or_,(q[j]for q in opts),nb).bit_count()for j,nb in [(1,a),(2,d)])<16:return
    if not rem:
        stats[1]+=1;return
    first=rem&-rem
    for p,x,y in opts:
        if not p&first:continue
        rec(rem^p,[q for q in opts if not q[0]&p],m-1,a|x,d|y)
 rec(full^g,[q for q in K if q[0]&g==0],8,0,0)
 return stats

def costs():
 # Two triples may use different 14,14,4-style partitions.
 freq=[x for x in combinations_with_replacement(range(4,15),3)if sum(x)==32]
 P=list(combinations(range(3),2))
 ok=[m for m in range(512)if all(any(m>>(i*3+j)&1 for i,j in product(u,v))for u,v in product(P,repeat=2))]
 def price(a,b):
    return min(sum(a[i]*b[j] for i,j in product(range(3),repeat=2)if m>>(i*3+j)&1)for m in ok)
 ans=min((price(a,b),a,b)for a,b in combinations_with_replacement(freq,2))
 return dict(triples=freq,grids=len(ok),cheapest=ans,actual=price([4,14,14],[4,14,14]))
def run():
 b.build(source)
 rep=load(f17)['classes']
 info={k:force(q['planes'],q['excess'])for k,q in rep.items()}
 L=list(families(fc.grid[1],True))
 M=list(families(fc.grid[2]))
 rem=Counter(a|v for a in L for v in M if not a&v)
 K=fc.P+fc.H
 x=[check_tiles(g,K) for g in rem]
 counts=list(map(sum,zip(*x)))
 assert not counts[-1]
 # Confirm all projection properties used in the short analytic part.
 for q in fc.TILE:
    code=fc.physical(q)
    side=b.extend(code)&b.S
    assert side.bit_count()==16*int(q in fc.grid[1] or q in fc.grid[2])
    for h in (0,4):
        col=Counter(((i>>h)&15)for i in b.bits(q))
        vals=list(col.get(i,0)for i in range(16))
        assert set(vals)==({0,4}if q in fc.grid[0]else ({1}if side else {0,2}))
        assert fc.tags(q,h).bit_count()==(3 if q in fc.grid[0]else(0 if side else 1))
 s=costs()
 return dict(forced=info,L=len(L),M=len(M),legal=sum(rem.values()),distinct=len(rem),nodes=counts[0],
             successes=counts[1],costs=s)
if __name__=='__main__':
 out=run()
 if (here/'input').is_dir():assert json.loads(json.dumps(out))==load(R/'layers-bound.json')
 else:
    from common import dump
    dump(R/'layers-bound.json',out)
 print('PASS',out)
