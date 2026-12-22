"""Enumerate full-core covers of the given support. Standard library only."""
from pathlib import Path
from itertools import combinations,product,permutations,combinations_with_replacement
from collections import Counter,defaultdict
from functools import lru_cache
import time,json,sys,math
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import balance as a
G=a.Q
B=range(4)
points=a.bits
def row(j):
    return tuple((j>>(2*i))&3 for i in B)
def pack(z):
    return sum(k<<(2*i) for i,k in enumerate(z))
def change(u,v):
    return tuple(G.index(tuple(v[p[u.index(j)]]for j in B))for p in G)
chg={(u,v):change(u,v)for u,v in product(G,repeat=2)}
def cosets():
    # Independent sets of 16 core strings must be affine totally singular flats.
    allowed=[sum(bool(t) for t in row(i))%2==0 for i in range(256)]
    spaces={(0,)}
    for _ in B:
        out=set()
        for U in spaces:
            for v in range(1,256):
                if v in U or not allowed[v]: continue
                z=tuple(v^x for x in U)
                if all(allowed[x]for x in z):
                    out.add(tuple(sorted(U+z)))
        spaces=out
    assert len(spaces)==270
    planes=set()
    for U in spaces:
        rest=(1<<256)-1
        while rest:
            x=next(points(rest))
            t=a.bitset(x^v for v in U)
            assert t&rest==t and t.bit_count()==16
            rest^=t;planes.add(t)
    assert len(planes)==4320
    return planes
U=list(combinations(B,2))
def tags(T,off):
    W=[(j>>off&3,j>>(off+2)&3)for j in points(T)]
    return sum(1<<(i*6+j)for i,R in enumerate(U[:3])for j,C in enumerate(U)if all((x in R)==(y in C)for x,y in W))
def tag3(t):return (t,tags(t,0),tags(t,4))
def build():
    P=[tag3(t)for t in grid[0]]
    other=cosets()
    for h in grid:
        assert set(h)<=other
        other-=set(h)
    H=[tag3(t)for t in sorted(other)]
    assert len(H)==2592
    assert all(l.bit_count()==r.bit_count()==3 for v,l,r in P)
    assert all(l.bit_count()==r.bit_count()==1 for v,l,r in H)
    assert all(not tags(t,0) and not tags(t,4) for h in grid[1:] for t in h)
    return P,H
grid=[[a.bitset(j for j in range(256) if row(j)[b]==p[row(j)[0]] and row(j)[d]==q[row(j)[c]]) for p,q in product(G,repeat=2)] for b,c,d in [(1,2,3),(2,1,3),(3,1,2)]]
P,H=build()
TILE=grid[0]+grid[1]+grid[2]+[a[0]for a in H]
dist=[v[1] for v in P[::24]]
assert len(set(dist))==24
def flip(t):return 6*(t//6)+5-t%6
def goals(k,t,F):
 if k*3+t<18+F.bit_count() or (3*k+t-18-F.bit_count())%2:return
 x0=18+F.bit_count()
 base=[1+((F>>i)&1)for i in range(18)]
 diag=[0,1,2,6,7,8,12,13,14]
 for B in combinations_with_replacement(diag,(k*3+t-x0)//2):
  ds=list(base)
  for z in B:ds[z]+=1;ds[flip(z)]+=1
  if any(sum(ds[j:j+6])<k for j in range(0,18,6)):continue
  if any(sum(ds[j+i]+ds[j+5-i]for j in (0,6,12))<k for i in range(3)):continue
  yield tuple(ds)
IDX=[list(points(z))for z in dist]
HAVE=[[j for j,v in enumerate(IDX) if i in v]for i in range(18)]
def fits(d,t,used=0,missed=()):
 # First positive cell, choose a touching permutation or H. Remove duplicates later.
 n=max(d);j=d.index(n)
 if n==0:
  if t==0:yield (missed,())
  return
 if t>0:
  y=list(d);y[j]-=1
  yield from fits(y,t-1,used,tuple(sorted(missed+(j,))))
 for a in HAVE[j]:
  if not all(d[h]>0 for h in IDX[a]):continue
  y=list(d)
  for h in IDX[a]:y[h]-=1
  for b,g in fits(y,t,used,missed):yield b,tuple(sorted(g+(a,)))
@lru_cache(None)
def enum(k,t,F):
 out=set();count=0
 for v in goals(k,t,F):
  count+=1;out.update(fits(v,t))
 return sorted(out)
def data():
 for k in range(5,10):
  for t in range(10-k):
   for f,F in enumerate([0,dist[0],1]):
    Y=enum(k,t,F)
    if not Y:continue
    for l in range(4,14-k-t):
     m=17-k-t-l
     if f and l>m:continue
     u=t-int(f==2)
     # When there are no H on either side the K,L,M counts are multiples of 4 after debiting F.
     if all(i>=0 and not((i+u)%2)and (t+int(f==2) or not i%4) for i in (k-int(f==1),l-int(f==0),m)):yield k,t,f,l,m,Y
def actions(f):
 V=[{i for i,d in enumerate(dist)if d>>j&1}for j in range(18)]
 for s in chg.values():
    H0=[V.index({s[i]for i in q})for q in V]
    if f==1 and s[0]!=0 or f==2 and H0[0]!=0:continue
    yield s,H0
@lru_cache(None)
def canon(f,k,t):
 perm=list(actions(f));U=set(enum(k,t,(0,dist[0],1)[f]))
 Z=[]
 while U:
    a=min(U);Z.append(a)
    h,p=a
    for s,w in perm:
        b=(tuple(sorted(w[i]for i in h)),tuple(sorted(s[i]for i in p)))
        U.discard(b)
 return Z
FULL=(1<<256)-1
def pview(z,a,b):
 return sum(1<<i for i in set(((v>>(2*a)&3)*4+(v>>(2*b)&3))for v in points(z)))
ADJ=[(0,2),(1,3),(0,3),(1,2)]
HH=defaultdict(list)
for v,c,b in H:HH[(c.bit_length()-1,b.bit_length()-1)].append(v)
def cov(z):return tuple(pview(z,i,j) for i,j in ADJ)
Hcov={v:cov(v)for v,c,b in H}
Lcov={v:cov(v) for v in grid[1]}
Fsets=[grid[1],[grid[0][0]],HH[0,0]]
Fcov=[Lcov,{grid[0][0]:cov(grid[0][0])},{v:Hcov[v]for v in HH[0,0]}]
def hseq(a,b):
 for p in sorted(set(permutations(b))):
    yield from product(*(HH[j] for j in zip(a,p)))
def margins(h,f,l,m):
 A=[]
 for t in range(4):
    q=f[t];count=(l if t<2 else m)
    req=count+len(h)-(q.bit_count()!=16)
    w=[req+int(q.bit_count()!=16)*((q>>i)&1)*(16//q.bit_count())-2*sum((Hcov[z][t]>>i)&1 for z in h)for i in range(16)]
    if any(v<4 or v%4 for v in w):return
    A.append(tuple(t//4 for t in w))
 return tuple(A)
def matching(k,t,f,l,m,Y):
 for j,a in enumerate(canon(f,k,t)):
    for b in canon(f,k,t)[:j+1]:
        # swap AB and CD preserves L and M families
        yield j,a,b
@lru_cache(None)
def generateh(aa,bb,f,l,m):
 res=[]
 for h in sorted(set(tuple(sorted(z))for z in hseq(aa,bb))):
    use=over=0
    for v in h:
        if over&v:break
        over|=use&v;use|=v
    else:
        for g in Fsets[f]:
            if over&~g:continue
            out=margins(h,Fcov[f][g],l,m)
            if out:res.append((h,g,use,over,out))
 return res
@lru_cache(None)
def compatible(poolF,slot):
 return tuple(g for g in Fsets[poolF] if not slot&~g)
def assignK(f,p,q,X=0,B=0,used=()):
 if not p:
    yield X,B,used
    return
 i,*remain=p
 for j,k in enumerate(q):
    if j and k==q[j-1]:continue
    a=grid[0][24*i+k]
    if a&B:continue
    if used and i==used[-1]//24 and k<used[-1]%24:continue
    o=B|(X&a)
    if o and not compatible(f,o):continue
    yield from assignK(f,remain,q[:j]+q[j+1:],X|a,o,used+(24*i+k,))
def fullgrid(k,t,f,l,m,Y):
 for v,(a,x),(b,y) in matching(k,t,f,l,m,Y):
    H0=generateh(a,b,f,l,m)
    if not H0:continue
    for used,twice,pos in assignK(f,x,y):
        for h,g,h0,h1,mar in H0:
            if twice&~g or h1&used or twice&h0 or h0&used&~g:continue
            left=FULL^(used|h0)
            second=g&~(twice|h1|used&h0)
            yield left,second,mar,tuple([grid[0][i]for i in pos])+h,g
G2=[(t,sum(1<<(4*i+p[i]) for i in range(4)),sum(1<<(4*i+u[i]) for i in range(4))) for mode in (1,2) for a,p in enumerate(G)for b,u in enumerate(G)for t in [grid[mode][24*a+b]]]
WIT={t:(a|(b<<16))<<(32*int(j>=576))for j,(t,a,b)in enumerate(G2)}
def completion(h1,h2):
 left=h1|h2;twice=h1&h2
 must=(1<<64)-1
 T=[v for v in WIT if not v&~left]
 def dfs(y,t,C,w):
    if not y:
        if not w:yield C
        return
    ok=[z for z in T if not z&~y]
    cover=mark=0
    for z in ok:cover|=z;mark|=WIT[z]
    if cover!=y or w&~mark:return
    k=(y&-y)
    for v in ok:
        if v&k:
            yield from dfs(y&~(v&~t),t&~v,C+[v],w&~WIT[v])
 yield from dfs(left,twice,[],must)

def finish():
 rows=[];packets=[];seen=set()
 for k,t,f,l,m,Y in data():
    test=Counter()
    for u,v,x,sets,g in fullgrid(k,t,f,l,m,Y):
        test['prefixes']+=1
        for part in completion(u,v):
            keys=tuple(sorted(sets+tuple(part)))
            assert len(keys)==17
            if keys in seen:continue
            seen.add(keys);test['pass']+=1
            packets.append(dict(k=k,t=t,f='LKH'[f],l=l,m=m,g=g,planes=keys))
    rows.append(dict(k=k,t=t,f='LKH'[f],l=l,m=m,sides=len(Y),orbits=len(canon(f,k,t)),tested=test['prefixes'],solutions=test['pass']))
 return rows,packets

# No arbitrary graph isomorphism is assumed. Only four independent symbol
# permutations and eight letter maps preserving {AB,CD} are factored out.
IK={u:i for i,u in enumerate(grid[0])}
@lru_cache(None)
def side_matches(p0,q0,sources,targets):
    out=[]
    for u in G:
        v=tuple(G[q0][u[G[p0].index(i)]] for i in B)
        tr=chg[u,v]
        if tuple(sorted(tr[i]for i in sources))==targets:out.append((u,v,tr))
    return out
def isomorphisms(X,Y):
    target=set(Y['planes'])
    assert len(target)==len(X['planes'])
    dest={IK[z] for z in target if z in IK}
    A0,B0=map(lambda g: tuple(sorted(g)),zip(*(divmod(z,24)for z in dest)))
    F=Y['g']
    for m in a.letter_actions:
        v=[pack(tuple(row(i)[k]for k in m))for i in range(256)]
        planes=[a.bitset(v[i]for i in points(j)) for j in X['planes']]
        defect=a.bitset(v[i]for i in points(X['g']))
        P0=sorted((j for j in planes if j in IK),key=lambda j:-(j&defect).bit_count())
        assert len(P0)==len(dest)==8
        fixed=(P0[0]&defect).bit_count()
        t=[divmod(IK[j],24)for j in P0]
        A,B1=zip(*t);A=tuple(sorted(A));B1=tuple(sorted(B1))
        rest=[list(map(row,points(z)))for z in planes if z not in IK]
        for g in sorted(dest):
            if (grid[0][g]&F).bit_count()!=fixed:continue
            p,q=divmod(g,24)
            left=side_matches(t[0][0],p,A,A0)
            right=side_matches(t[0][1],q,B1,B0)
            for (c,d,h),(e,f,z) in product(left,right):
                if any(24*h[i]+z[j] not in dest for i,j in t):continue
                if all(sum(1<<(c[i]+4*d[j]+16*e[k]+64*f[l]) for i,j,k,l in s)in target for s in rest):
                    yield [G.index(m),G.index(c),G.index(d),G.index(e),G.index(f)]
def verify_planes():
    assert len(HH)==324 and all(len(s)==8 for s in HH.values())
    assert len(TILE)==4320
    # Verify directly the 18 signed tests and the uniform / permutation /
    # half-and-half marginals that the side enumeration uses.
    for t in TILE:
        rr=list(map(row,points(t)))
        m=next((s for s in range(3) if t in grid[s]),3)
        for j,(i,k) in enumerate([(0,1),(2,3)]+ADJ):
            u=Counter((x[i],x[k])for x in rr)
            assert sorted(u.values())==([2]*8 if m==3 else [4]*4 if m==j//2 else [1]*16)
            if j<2:
                mask=tags(t,4*j)
                for h in range(18):
                    alpha,beta=U[h//6],U[h%6]
                    signed=sum(1 if ((x[i]in alpha)==(x[k]in beta)) else -1 for x in rr)
                    assert signed==16*(((mask>>h)&1)-((mask>>flip(h))&1))
def physical(v):
    return a.bitset(a.id_core[row(i)]for i in points(v))
def verify_targets(packets):
    reps={};actions={};seen=Counter()
    for T in packets:
        mats=T['planes'];f=T['f']
        cnt=Counter(i for v in mats for i in points(v))
        assert len(cnt)==256 and set(cnt.values())=={1,2}
        assert a.bitset(i for i in cnt if cnt[i]==2)==T['g']
        assert T['g']in TILE
        assert all(a.legal(physical(v))for v in mats)
        reps.setdefault(f,T)
        maps=list(isomorphisms(reps[f],T))
        assert len(maps)==len(set(tuple(t)for t in maps))>0
        actions.setdefault(f,len(maps))
        assert len(maps)==actions[f]
        seen[f]+=1
    assert actions=={'L':32,'H':16}
    return reps,{f:dict(reduced=seen[f],stabilizer=k,orbit=8*24**4//k)for f,k in actions.items()}

def count_assignments(word):
    # Exactly one assignment per noncore. All 16 core terms of every plane are required.
    ps=[physical(x) for x in word['planes']]
    sets=[a.extend(x) for x in ps]
    D={i:a.bitset(j for j,x in enumerate(sets)if x>>i&1) for i in points(a.mask&~a.core)}
    for j in range(17):
        fixed=a.bitset(i for i,z in D.items()if z==1<<j)
        assert a.legal(fixed)
        for i in D:
            if fixed&a.graph[i]: D[i]&=~(1<<j)
    assert all(D.values())
    piv=[i for i in points(a.minor) if a.graph[i]]
    assert len(piv)==4 and a.legal(a.bitset(piv))
    rest=[i for i in D if i not in piv]
    assert all(not D[i]&D[j] or not (a.graph[i]>>j&1) for i,j in combinations(rest,2))
    block=Counter((D[i],tuple(j for j,x in enumerate(piv)if a.graph[x]>>i&1)) for i in rest)
    ways=0;trials=0;valid=0
    for move in product(*(points(D[i])for i in piv)):
        trials+=1
        value=1
        for (d,Q),count in block.items():
            for j in Q:d&=~(1<<move[j])
            value*=d.bit_count()**count
            if not value:break
        valid+=bool(value)
        ways+=value
    R=a.bitset(i for i,v in enumerate(word['planes'])if v in IK)
    # Eight K planes are the only possible hosts for these entries.
    must=sum(1 for d in D.values() if not d&~R)
    keep=sum(1 for v in points(a.core) if all(R>>i&1 for i,t in enumerate(ps) if t>>v&1))
    return dict(fixed_peripheral=must,fixed_core=keep,full=must+128,reduced=must+keep,
                choices=[D[v].bit_count() for v in piv],trials=trials,valid=valid,ways=ways)
def witness(pack,t,record,keep):
    # Reconstruct original full assignment even for a pruned witness.
    groups=a.load(pack)
    assert len(groups)==17
    vs=[a.bitset(a.words.index(w)for w in g)for g in groups]
    assert sum(map(len,groups))==sum(g.bit_count()for g in vs)==630+16*keep
    assert a.reduce(a.or_,vs)==a.mask
    target=record['full' if keep else 'reduced']
    assert max(map(len,groups))==(target+7)//8
    for x,v in zip(vs,t['planes']):
        s=physical(v)
        assert not (x&a.core&~s) and a.legal(x|s)
        if keep:assert s==x&a.core
    return list(map(len,groups))
def run(d):
    a.build(Path(__file__).resolve().parents[4]/'cases/lih/lih_jw.json')
    verify_planes()
    rows,packets=finish()
    reps,classes=verify_targets(packets)
    result=0
    for f,r in reps.items():
        q=classes[f]
        q['planes']=list(r['planes']);q['excess']=r['g']
        q['assignments']=count_assignments(r)
        q['full_sizes']=witness(d/('core-'+f+'-1.json'),r,q['assignments'],True)
        q['pruned_sizes']=witness(d/('core-'+f+'-0.json'),r,q['assignments'],False)
        result+=q['assignments']['ways']*q['orbit']
    return dict(checks=rows,classes=classes,total=result)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run Python without -O')
    got=run(ROOT/'data')
    assert got==a.load(ROOT/'logs'/'full17.json')
    print('PASS full-core classification. Full covers, one assignment per noncore:',got['total'])
