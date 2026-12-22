"""Matching to a second catalogue under the predeclared rule. Standard library."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from hip_verify import *
sin,cos=math.sin,math.cos
arc=math.pi/648000
def vec(x,y):
    return (cos(x)*cos(y),sin(x)*cos(y),sin(y))
def get_hip(catalog,I):
    out={}
    with gzip.open(catalog,'rt',encoding='latin1') as f:
        for line in f:
            if line.startswith('line[1] ='):hdr=line.split(' = ')[1].strip().split()
            if line.startswith('<DATA>'):break
        for line in f:
            if not line.startswith('HIP '):continue
            v=line.split('|')
            if int(v[5]) not in I:continue
            t=dict(zip(hdr,v));k=int(t['hip_number'])
            out[k]=tuple(float(t[s]) for s in ['ra_deg','dec_deg','pm_ra','pm_dec','parallax'])
    assert set(out)==I
    return out
def project(coords,shift):
    a,b,dx,dy,_=coords
    x,y=math.radians(a),math.radians(b)
    east=(-sin(x),cos(x),0)
    north=(-cos(x)*sin(y),-sin(x)*sin(y),cos(y))
    u=(dx*24.75/1000+shift)*arc
    v=dy*24.75/1000*arc
    w=tuple(t+u*d+v*g for t,d,g in zip(vec(x,y),east,north))
    n=math.hypot(*w)
    return tuple(q/n for q in w)
def arc_dist(v,t):return 2*math.asin(min(1,math.dist(v,t)/2))/arc
def refs(path):
    rows=path.read_text(encoding='utf8').splitlines()
    h=next(i for i,x in enumerate(rows) if x.startswith("ID\tName\tGaiaDR3"))
    out=[]
    for row in rows[h+3:]:
        if not row.strip():continue
        a=row.split('\t')
        assert len(a)==11
        t,name,source,p,j,x,y,gm,plx,ua,ub=(v.strip() for v in a)
        assert float(gm)<=13 and 0<=float(p)<=1
        out.append((float(y),vec(math.radians(float(x)),math.radians(float(y))),
                    int(t),name,source,float(p),int(j),float(gm)))
    return sorted(out)
def lookup(G,H,shift=0):
    s=[v[0] for v in G];store={}
    for i,v in H.items():
        dot=project(v,shift)
        dec=math.degrees(math.atan2(dot[2],math.hypot(*dot[:2])))
        records=[]
        for row in G[bisect.bisect_left(s,dec-.001):bisect.bisect_right(s,dec+.001)]:
            d=arc_dist(dot,row[1])
            if d<=2.05:records.append((d,*row[2:]))
        if records:store[i]=records
    return store
def censor(hits,R,prob,inside):
    ips=defaultdict(set);sel={};ambiguity=0
    for i,raw in hits.items():
        rays=[row for row in raw if row[0]<=R]
        if not rays:continue
        for row in rays:ips[row[3]].add(i)
        if len({x[3] for x in rays})!=1:ambiguity+=1;continue
        avail=[row for row in rays if row[4]>=prob and (not inside or row[5])]
        if len(set(row[1] for row in avail))==1:sel[i]=min(avail)
    keep={i:row for i,row in sel.items() if len(ips[row[3]])==1}
    return keep,dict(one_to_many=ambiguity,many_to_one=sum(len(z)>1 for z in ips.values()),sources=len(ips))
def score(parts,ref):
    def pairs(n):return n*(n-1)//2
    allIDs=set();G=[];hit=qual=equal=other=0
    for i,C in enumerate(parts,1):
        K=Counter((ref[j][1],ref[j][2]) for j in C if j in ref)
        allIDs.update(K)
        size=sum(K.values());same=sum(pairs(n)for n in K.values())
        hit+=size;equal+=same;other+=pairs(size)-same
        ok=max(K.values(),default=0)>=3;qual+=ok
        G.append(dict(g=i,n=len(C),hits=size,three=ok,same=same,different=pairs(size)-same,
                 names=[(key[1],n)for key,n in sorted(K.items(),key=lambda r:(-r[1],r[0]))]))
    return dict(count=len(parts),stars=sum(map(len,parts)),matched=hit,ids=len(allIDs),three=qual,same=equal,different=other,individual=G)
def compute(data):
    h=raw(data/'nasa-main.tdat.gz')
    dec,I,J=inputs(h)
    H=get_hip(data/'nasa-main.tdat.gz',I)
    arcfile=data/'gaia.tsv'
    from inputs import check_tsv
    check_tsv(arcfile)
    G=refs(arcfile)
    src=load(data/'sky-results.json')['groups']
    designs={k:src[k]['groups']for k in ['P','S','S406']}
    obj={k:set(sum(parts,[]))for k,parts in designs.items()}
    extra=[g for g,b in enumerate(src['cross'],1) if not b]
    designs['new15']=[designs['S'][i-1]for i in extra]
    for key,a,b in [('new134','S','P'),('gain','S406','P'),('loss','P','S406')]:
        designs[key]=[sorted(set(row)-obj[b]) for row in designs[a] if set(row)-obj[b]]
    records={}
    for offset in [0,60,-60]:
        matches=lookup(G,H,offset)
        variants=[('main',1,.5,False),('tight',.3,.5,False),('broad',2,.5,False),('p90',1,.9,False),('jacobi',1,.5,True)] if not offset else [('shift'+str(offset),1,.5,False)]
        for name,d,p,j in variants:
            ref,n=censor(matches,d,p,j)
            out={}
            for tag,groups in designs.items():
                out[tag]=score(groups,ref)
                if name!='main':out[tag].pop('individual')
            records[name]=dict(stats=n,hit_count=len(ref),out=out)
            if name=='main':
                records[name]['matches']=ref
                records[name]['extra_groups']=extra
    return dict(lines=len(G),sources=len({x[4]for x in G}),ids=len({x[2]for x in G}),profiles=records)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    directory=Path(sys.argv[1])if len(sys.argv)>1 else here/'data'
    q=compute(directory)
    expect=load(directory/'gaia-results.json')
    confirm(q,expect)
    for k in ('P','S','S406'):
        print(k,{i:d for i,d in q['profiles']['main']['out'][k].items()if i!='individual'})
    print('PASS catalogue crossmatch')
