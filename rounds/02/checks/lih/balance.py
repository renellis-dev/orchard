"""Standalone Python >=3.10, no solver. Rebuild the graph from the 630 Pauli strings."""
from pathlib import Path
import hashlib, json,sys,itertools,math,time
from collections import Counter,defaultdict
from functools import lru_cache
from operator import xor,or_
from functools import reduce
from itertools import product,permutations,combinations
ROOT=Path(__file__).resolve().parent
def load(p):return json.loads(Path(p).read_text(encoding='utf8'))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def bits(q):
    while q:
        p=q&-q;yield p.bit_length()-1;q^=p
def bitset(seq):return reduce(or_,(1<<v for v in seq),0)
def encode(s):
    assert len(s)==12 and set(s)<=set('IXYZ')
    return sum((int(q in 'XY')+2*int(q in 'ZY'))<<(2*i)for i,q in enumerate(s))
def generate(j):
    return encode('Z'*(j//2)+'XY'[j%2]+'I'*(11-j//2))
def anticomm(v,w):
    return sum(u!=z and 'I' not in (u,z) for u,z in zip(v,w))%2
ordinary=(0,1,2,5)
letters=range(4)
Q=list(permutations(letters))
# Preserve the unordered pair of edges AB,CD.
letter_actions=[p for p in Q if p[0]//2==p[1]//2]
def build(path):
    global words,N,mask,labels,inv,typ,id_core,roles,graph,sym,core,S,K,Z,minor,scope,planes
    assert sha(path)=='86da70308552850a56045fdae64003b3760980d8b365056306802e18f9999d6f'
    words=sorted(load(path));N=len(words);assert N==630
    g=list(map(generate,range(24)))
    table={reduce(xor,(g[j] for j in u)):u for m in [2,4]for u in combinations(range(24),m)}
    assert len(table)==math.comb(24,2)+math.comb(24,4)
    labels=[table[encode(v)] for v in words];inv={t:i for i,t in enumerate(labels)}
    typ=[]
    for y in labels:
        norm=[k%4 for k in y if k//4 in ordinary]
        if len(set(norm))==4:t='C'
        elif not norm:
            t='Z' if len(y)==2 or (len({k//4 for k in y})==2 and all((k^1)in y for k in y)) else 'D'
        elif set(norm) in ({0,1},{2,3}):t='K'
        else:
            assert len(norm)==2 and len(set(k//4 for k in y if k//4 not in ordinary))==1
            t='S'
        typ.append(t)
    roles={z:bitset(i for i,t in enumerate(typ)if t==z) for z in 'CSKZD'}
    core,S,K,Z,minor=[roles[q] for q in 'CSKZD']
    scope=core|S|K|Z
    assert [(v.bit_count()) for v in (core,S,K,Z,minor)]==[256,128,232,8,6]
    mask=(1<<N)-1
    packed=[bitset(y)for y in labels]
    graph=[]
    for i,v in enumerate(words):
        edges=0
        for j,w in enumerate(words):
            flag=(packed[i]&packed[j]).bit_count()%2
            if j<i:assert anticomm(v,w)==flag
            edges|=flag<<j
        graph.append(edges)
    id_core={row:inv[tuple(sorted(4*ordinary[row[j]]+j for j in letters))] for row in product(letters,repeat=4)}
    sym=[[4*(7-k//4)+k%4 if k//4 in (3,4) else k for k in range(24)]]
    for p in letter_actions:
        sym.append([4*(k//4)+p[k%4]for k in range(24)])
    for j in letters:
        for q in Q:
            sym.append([4*ordinary[q[ordinary.index(k//4)]]+j if k%4==j and k//4 in ordinary else k for k in range(24)])
    for f in sym:
        assert sorted(f)==list(range(24))
        assert all(typ[inv[tuple(sorted(f[u]for u in v))]]==typ[i]for i,v in enumerate(labels))
    for kind in (core,S):
        start=next(bits(kind));orbit={start};todo=[start]
        while todo:
            v=labels[todo.pop()]
            for f in sym:
                k=inv[tuple(sorted(f[u]for u in v))]
                if k not in orbit:orbit.add(k);todo.append(k)
        assert bitset(orbit)==kind
    planes=[]
    for b,e,c in [(1,2,3),(2,1,3),(3,1,2)]:
        values=[]
        for x,y in product(Q,repeat=2):
            t=bitset(k for row,k in id_core.items() if row[b]==x[row[0]]and row[c]==y[row[e]])
            assert t.bit_count()==16
            values.append(t)
        planes.append(values)
    extend.cache_clear()
def common(x,F):
    for i in bits(x):F&=~graph[i]
    return F
@lru_cache(None)
def extend(x):return common(x,mask)
def legal(x):return not x&~common(x,x)
def validate_groups(pack,allow=None):
    groups=load(pack)
    assert len(groups)==17
    vs=[bitset(words.index(w)for w in g)for g in groups]
    assert all(a.bit_count()==len(b)and legal(a)for a,b in zip(vs,groups))
    assert reduce(or_,vs)==mask
    if allow is None:
        assert sum(map(len,groups))==630 and max(map(len,groups))==42
    else:assert all((s&core)==t for s,t in zip(vs,allow))
    return dict(sizes=list(map(len,groups)),pairs=sum(math.comb(len(g),2)for g in groups))

def mixed(c,s):
    # The four cross terms have a common value in the special positions.
    # Their ordinary coordinates all come from one core word of the same group.
    positions=[];stars=set();values={}
    for i in bits(s):
        pair=[]
        for j in labels[i]:
            if j//4 in ordinary:
                values.setdefault(j%4,set()).add(ordinary.index(j//4))
                pair.append(j%4)
            else:stars.add(j//4)
        positions.append(tuple(sorted(pair)))
    assert len(stars)==1 and sorted(positions)==[(0,2),(0,3),(1,2),(1,3)]
    assert all(len(values[t])==1 for t in letters)
    key=tuple(next(iter(values[j]))for j in letters)
    assert (c>>id_core[key])&1
    rs=[q for q,v in id_core.items() if c>>v&1]
    for i in letters:
        assert all(sum(x[i]==j for x in rs)==(1 if key[i]==j else 3) for j in letters)
    for i,j in product((0,1),(2,3)):
        assert all(sum(x[i]==b and x[j]==e for x in rs)==int((key[i]==b)==(key[j]==e))
                   for b,e in product(letters,repeat=2))

def profiles():
    # Maximal sets through one fixed S and, separately, large sets through a fixed core.
    s_anchor=next(bits(S));u_anchor=next(bits(core))
    countS=Counter();countC=Counter();knots=[]
    opp=[x|(1<<k)for k,x in enumerate(graph)]
    ready={v for g in planes[1:]for v in g}
    kset={u for u in planes[0]}
    assert all((graph[i]&Z).bit_count()==6 for i in bits(S))
    assert all(not graph[i]&(core|K|Z) for i in bits(Z))
    def enumerate_sets(which,chosen,P,X,must):
        if P.bit_count()+chosen.bit_count()<must:return
        if not P:
            if X:return
            c=chosen&core;s=chosen&S;k=chosen&K
            a,b,h=c.bit_count(),s.bit_count(),k.bit_count()
            if which==1:
                countS[a,b,h]+=1
                if (a,b,h)==(10,4,28):
                    mixed(c,s)
                    return
                if a==b==16 and h==0:
                    assert c in ready and not(s&~extend(c))
                    assert extend(c)&S==s and common(c,core)==c
                    assert all((graph[j]&s).bit_count()>=8 for j in bits(Z))
                else:assert a+b+h<=28 and b<=12 and (b!=12 or a<=10)
            else:
                countC[a,b,h]+=1
                if a==16:assert c in kset and common(c,core|K)==chosen
                else:assert (a,b,h)==(12,0,24);knots.append(chosen)
            return
        vals=P|X
        n=1000;test=P
        while vals:
            flag=vals&-vals;vals-=flag
            q=opp[flag.bit_length()-1]&P
            w=q.bit_count()
            if w<n:
                if not w:return
                n=w;test=q
        while test:
            t=test&-test;test-=t
            neighbor=~opp[t.bit_length()-1]
            enumerate_sets(which,chosen|t,P&neighbor,X&neighbor,must)
            P-=t;X|=t
    def fixed(i,F,tag,minimum):
        enumerate_sets(tag,1<<i,F&~opp[i],0,minimum)
    fixed(u_anchor,core|K,2,24)
    assert countC=={(16,0,52):36,(12,0,24):486}
    global anchor12
    anchor12=knots
    fixed(s_anchor,core|S|K,1,0)
    assert sum(countS.values())==343269
    return dict(maximal_s=[[a,b,c,n]for (a,b,c),n in sorted(countS.items())],
        core_atleast24=[[a,b,c,n]for (a,b,c),n in sorted(countC.items())])

def check_positions():
    # For each direction the two choices of special value are different terms.
    cross={}
    for i in bits(S):
        v=sorted((t%4,ordinary.index(t//4))for t in labels[i]if t//4 in ordinary)
        stars=tuple(t//4 for t in labels[i] if t//4 not in ordinary)
        assert len(stars)==2 and stars[0]==stars[1]
        (a,b),(c,d)=v
        key=(2*a+c-2,4*b+d,stars[0])
        assert key not in cross
        cross[key]=i
    assert set(cross)==set(product(letters,range(16),(3,4)))
    for j,(i,k) in enumerate([(0,3),(1,2)]):
        for index,e in enumerate(planes[1+j]):
            p,q=map(Q.__getitem__,divmod(index,24))
            want=bitset(cross[h,4*b+t[b],s]for h,t in ((i,p),(k,q)) for b in letters for s in [3,4])
            assert extend(e)&S==want and legal(e|want)
    assert len(set().union(*planes))==1728
    for j,family in enumerate(planes):
        for e in family:
            rows=[u for u,v in id_core.items()if e>>v&1]
            assert legal(e)
            for i in letters:
                assert sorted(Counter(z[i]for z in rows).values())==[4]*4
            for a,b in product((0,1),(2,3)):
                target=[4]*4 if j==(1 if a==b-2 else 2) else [1]*16
                assert sorted(Counter((z[a],z[b])for z in rows).values())==target

def layouts():
    # Enumerate all decompositions into four permutation matrices, then pair them.
    cover=[bitset(4*i+p[i]for i in letters)for p in Q]
    latin=[row for row in combinations(range(24),4)if reduce(or_,(cover[i]for i in row))==65535]
    assert len(latin)==24
    def join(u,v):return tuple(sorted(24*i+j for i,j in zip(u,v)))
    def dec(p):return tuple(zip(*(divmod(i,24)for i in p)))
    def remap(a,c):
        return tuple(Q.index(tuple(c[p[a.index(j)]]for j in letters))for p in Q)
    ch={(a,c):remap(a,c)for a,c in product(Q,repeat=2)}
    def perm_pair(z,p,q):
        u,v=dec(z)
        return join((p[i]for i in u),(q[j]for j in v))
    both={join(f,q)for f,h in product(latin,repeat=2)for q in permutations(h)}
    left={z for z in both if z[0]==0}
    right={z:sum(planes[2][i] for i in z)for z in both}
    assert (len(left),len(right))==(96,13824)
    # Pin one L. For each possible image of this anchor use all changes
    # of A,B, with C,D uniquely determined. Retain the stabilizer on M.
    global layout_pairs
    layout_pairs=[]
    reps=[];counts=Counter();sides=[]
    for z in sorted(left):
        if z not in left:continue
        rep=sum(planes[1][i] for i in z)
        stabilizer=[];actions=set()
        for a,b in product(Q,repeat=2):
            for i,j in zip(*dec(z)):
                c=next(t for t in Q if ch[a,t][i]==0)
                d=next(t for t in Q if ch[b,t][j]==0)
                im=perm_pair(z,ch[a,c],ch[b,d]);assert im in both and im[0]==0
                left.discard(im);actions.add(im)
                if im==z:stabilizer.append((ch[a,d],ch[b,c]))
        assert len(actions)*len(stabilizer)==2304
        selected={q for q,h in right.items() if (rep&h).bit_count()<=10}
        n=0;t=len(selected)
        for q in sorted(selected):
            if q not in selected:continue
            orb={perm_pair(q,p,u)for p,u in stabilizer}
            assert orb<=selected
            selected-=orb
            residual=core&~(rep|right[q])
            k=residual.bit_count()-128
            layout_pairs.append([planes[1][i]for i in z]+[planes[2][i]for i in q])
            reps.append(residual);counts[k]+=1;n+=1
        assert not selected
        sides.append([len(actions),len(stabilizer),t,n])
    assert not left and sum(p[0]for p in sides)==96 and counts=={0:51,4:25,8:173,9:1,10:42}
    return reps,dict(choices=sides,types=sorted(map(list,counts.items())))

def all12():
    seed=next(bits(core))
    init=next(t for t in id_core if id_core[t]==seed)
    out=set()
    items=[list(bits(v))for v in anchor12]
    for row in id_core:
        f=[4*ordinary[ordinary.index(k//4)^init[k%4]^row[k%4]]+k%4 if k//4 in ordinary else k for k in range(24)]
        perm=[1<<inv[tuple(sorted(f[k]for k in u))] for u in labels]
        for T in items:out.add(sum(perm[i]for i in T))
    assert len(out)==256*486//12
    return sorted(out)

def nine(rem,P,H,B):
    O=rem.bit_count()-128
    F=rem|K
    hits=Counter()
    data=sorted([(z&F,z&rem,(z&rem).bit_count())for z in P if z&rem],key=lambda v:(-v[2],v[0]))
    chosen=[0]*8;patterns=[]
    def visit(lo,i,left):
        hits[i]+=1
        if i==0:
            eligible=F
            for j in bits(left):
                eligible&=~graph[j]
                if left&~eligible:return
            s=eligible.bit_count()
            hits[100+s]+=1
            if s>=24+O:
                assert O==0 and s==24 and left.bit_count()==16 and eligible&K==eligible
                assert not extend(eligible)&(core|S)
                assert all((v&core).bit_count()==16 and legal(v)for v in chosen)
                assert (reduce(or_,chosen)&core)==rem
                patterns.append([eligible]+[v&core for v in chosen])
            return
        k=(left&rem).bit_count()
        for j in range(lo,len(data)-i+1):
            z,R,w=data[j]
            if i*w+16<k:break
            if (left&R).bit_count()+(i-1)*w+16<k:continue
            chosen[i-1]=z
            visit(j+1,i-1,left&~z)
    visit(0,8,F)
    for x in range(2,1+(16-O)//4):
        # choose x (12,24) sets. Even if all other sets hit 16 or 12 core atoms,
        # any one H must hit at least 12 - (16-O-4*x) of the residual core.
        need=max(12-(16-O-4*x),O)
        pool=[v&F for v in H if (v&rem).bit_count()>=need]
        if not pool:continue
        indexes=None
        def choose(left,num):
            nonlocal indexes
            hits[20+x]+=1
            if (left&B).bit_count()>4*num or (left&rem).bit_count()>12*num or left.bit_count()>36*num:return
            if not left:raise ValueError('short',x)
            if num==1:
                possible=F
                for i in bits(left):
                    possible&=~graph[i]
                    if left&~possible:return
                if possible.bit_count()<24+O:return
                raise ValueError('try',x,left,possible.bit_count(),O)
            if indexes is None:
                indexes={i:0 for i in bits(F)}
                for j,T in enumerate(pool):
                    bit=1<<j
                    for v in bits(T):indexes[v]|=bit
            q=min(bits(left),key=lambda i:indexes[i].bit_count())
            for i in bits(indexes[q]):
                choose(left&~pool[i],num-1)
        def repeat(lo,i,left):
            hits[10+x]+=1
            k=(left&rem).bit_count()
            if k>16*i+12*x or (left&B).bit_count()>12*i+4*x:return
            if not i:
                choose(left,x);return
            for j in range(lo,len(data)-i+1):
                z,R,u=data[j]
                if i*u+12*x<k:break
                if (left&R).bit_count()+(i-1)*u+12*x<k:continue
                repeat(j+1,i-1,left&~z)
        repeat(0,9-x,F)
    return hits,patterns

def exclude(reps):
    H=all12()
    P=[extend(v)&(core|K)for v in planes[0]]
    B=bitset(i for i in bits(K)if len(labels[i])==4 and all(h//4 in ordinary for h in labels[i]))
    assert B.bit_count()==72
    assert all(t.bit_count()==68 and (t&B).bit_count()==12 and t&core==v and legal(t) for t,v in zip(P,planes[0]))
    assert all((t&B).bit_count()==4 and t.bit_count()==36 and legal(t) for t in H)
    stats=Counter();by_shape=[]
    found=[]
    for rem,LM in zip(reps,layout_pairs,strict=True):
        val,solutions=nine(rem,P,H,B)
        for v in solutions:found.append(dict(tail=v[0],planes=v[1:]+LM))
        stats.update(val)
        by_shape.append([rem.bit_count()-128,sorted(map(list,val.items()))])
    assert len(found)==4
    return dict(patterns=found,counts=sorted(map(list,stats.items())),by_shape=by_shape)
def split(g,k):
    a=630//k;b=(629+k)//k
    lo=[(len(h)+b-1)//b for h in g];hi=[len(h)//a for h in g]
    if sum(lo)>k or k>sum(hi) or any(v>x for v,x in zip(lo,hi)):return
    n=k-sum(lo)
    for j,v in enumerate(lo):
        t=min(n,hi[j]-v);lo[j]+=t;n-=t
    assert n==0
    return [v[i::c]for v,c in zip(g,lo)for i in range(c)]

def partition(k,templates):
    if not 17<=k<=630:raise ValueError('17 <= k <= 630')
    if k<=19:return templates[k-17]
    for v in templates[3:]:
        h=split(v,k)
        if h:return h
    raise ValueError(k)
def check(g):
    assert sorted(itertools.chain(*g))==list(range(1,631))
    assert all(h and legal(bitset(i-1 for i in h))for h in g)
def stats(k,g):
    check(g)
    sizes=sorted(map(len,g),reverse=True)
    assert len(sizes)==k
    if k<20:
        expect={17:[42]*8+[33]*6+[32]*3,18:[37]*8+[36]*2+[33]*6+[32]*2,19:[34]*5+[33]*12+[32]*2}
        assert sizes==expect[k]
    else:assert sizes[0]-sizes[-1]<=1
    return [k,sizes[0],sizes[-1],sum(math.comb(j,2)for j in sizes)]
def run(d,fast=False):
    build(Path(__file__).resolve().parents[4]/'cases/lih/lih_jw.json')
    templates=load(d/'solutions.json')
    assert len(templates)==54
    for g in templates:check(g)
    output=dict(spectrum=[stats(k,partition(k,templates))for k in range(17,631)])
    if fast:return output
    check_positions()
    output['profile']=profiles()
    print('S and core profiles verified.',flush=True)
    reps,output['families']=layouts()
    output['nine']=exclude(reps)
    return output
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run Python without -O')
    d=ROOT/'data'
    if '--groups' in sys.argv:
        k=int(sys.argv[sys.argv.index('--groups')+1])
        build(Path(__file__).resolve().parents[4]/'cases/lih/lih_jw.json')
        groups=partition(k,load(d/'solutions.json'))
        stats(k,groups)
        print(json.dumps([[words[i-1]for i in g]for g in groups]))
    else:
        quick='--quick' in sys.argv
        got=run(d,quick)
        exp=load(ROOT/'logs'/'balance.json')
        assert all(exp[k]==v for k,v in got.items()) and (quick or got==exp)
        print('PASS 614 partitions. First three [groups, maximum, minimum, pairs]:',got['spectrum'][:3])
        if not quick:print('PASS lower-bound searches',got['nine']['counts'])
