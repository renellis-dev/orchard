"""Exact comparison certificate for a DBSCAN catalogue.

Python 3.10+, no third-party dependencies. Integer arguments are scaled degrees
for the catalogue. For angular distances we only compare cosines with rigorous
fixed-point error bounds. Decimal angles printed in results are labels only.
"""
from pathlib import Path
import sys,math,gzip,itertools,json,csv,hashlib,re,bisect
from decimal import Decimal
from collections import Counter,defaultdict
from fractions import Fraction
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
D=10**8
S=10**24
def load(p):return json.loads(Path(p).read_text(encoding='utf-8-sig'))
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def raw(catalog):
    assert sha(catalog)=='e0e1e94344ada0010a1843c03cd4fc0e5276d28c5e2770bd86b7361ecc0fe10d'
    rows={};good=0
    def fixed(x,n):
        t=Decimal(x)*n
        assert t==int(t)
        return int(t)
    with gzip.open(catalog,'rt',encoding='latin1') as f:
        for line in f:
            if line.startswith('line[1] ='): headers=line.split(' = ')[1].strip().split()
            if line.startswith('<DATA>'):break
        for line in f:
            if not line.startswith('HIP '):continue
            row=dict(zip(headers,line.rstrip().split('|')))
            i=int(row['hip_number'])
            assert i not in rows
            v=[row[q] for q in ('parallax','pm_ra','pm_dec','bt_mag','vt_mag')]
            rows[i]=None
            if not all(v):continue
            good+=1
            b,t=[fixed(y,1000) for y in v[-2:]]
            flt=float(v[-2])-float(v[-1])<-.05
            if b-t!=-50:assert flt==(b-t< -50)
            if b-t<=-50:
                x,y=[fixed(row[a],D) for a in ['ra_deg','dec_deg']]
                assert 0<=x<360*D and -90*D<=y<=90*D
                rows[i]=(x,y,b,t,int(flt))
    assert len(rows)==118218 and good==114820
    return {i:q for i,q in rows.items()if q}
def catalogue(data):
    tsv=data/'tablea1.tsv'
    from inputs import check_tsv
    check_tsv(tsv)
    Y=defaultdict(list)
    for a,b in re.findall(r'^ *(\d+)\t *(\d+) *$',tsv.read_text(encoding='latin1'),flags=re.M):Y[int(a)].append(int(b))
    assert set(Y)==set(range(1,36))
    groups=[sorted(Y[i]) for i in range(1,36)]
    assert len(set(sum(groups,[])))==sum(map(len,groups))==406
    assert sha(data/'prediction.json')==load(data/'locked.json')['expected_sha']
    assert groups==load(data/'prediction.json')
    return groups
def inputs(H):
    dec={i for i,(_,_,b,v,_)in H.items() if b-v< -50}
    J=set(H)
    fl={i for i,z in H.items() if z[-1]}
    assert dec<=fl<=J and (len(dec),len(fl),len(J))==(4125,4142,4174)
    assert all(H[i][2]-H[i][3]==-50 for i in J-dec)
    return dec,fl,J

def pi_bounds():
    # Machin identity, alternating series with the first unused term.
    def arc(q):
        n=24
        lower=sum(Fraction((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))
        return lower,lower+Fraction(1,(2*n+1)*q**(2*n+1))
    a,b=arc(5);c,d=arc(239)
    l,u=16*a-4*d,16*b-4*c
    return int(S*l),-((-S*u)//1)
PL,PU=map(int,pi_bounds())
assert PU-PL==1 and 3*S<PL<PU<4*S

def trig(a,sine):
    # Inputs are integer 1e-8 degrees. Range reduction precedes Taylor sums.
    a=(a+180*D)%(360*D)-180*D
    negative=sine and a<0
    a=abs(a)
    lo=PL*a//(180*D);hi=-((-PU*a)//(180*D))
    x,y=(lo,hi) if sine else (S,S)
    left=right=0
    for j in range(23):
        if j&1:left-=y;right-=x
        else:left+=x;right+=y
        deg=2*j+int(sine)
        den=(deg+1)*(deg+2)*S*S
        x=(x*lo*lo)//den
        y=-((-y*hi*hi)//den)
    # Term 23 has negative sign and the tail is decreasing.
    left-=y
    if negative:return -right,-left
    return left,right

def prodint(A,B):
    vals=[x*y for x in A for y in B]
    return min(vals)//S,-((-max(vals))//S)
def unit(H):
    V={};eta=0
    for i,(x,y,*_) in H.items():
        c=trig(y,False)
        L=[prodint(c,trig(x,False)),prodint(c,trig(x,True)),trig(y,True)]
        point=tuple((a+b)//2 for a,b in L)
        eta=max(eta,max(max(v-a,b-v)for (a,b),v in zip(L,point)))
        V[i]=point
    return V,eta
def sphere_code(v,w):return S*S-(v[0]*w[0]+v[1]*w[1]+v[2]*w[2])
def as_angle(dist):
    return round(math.degrees(2*math.asin(math.sqrt(dist/(2*S*S)))),12)
def flat_code(x1,y1,x2,y2):
    a=abs(x1-x2)
    return min(a,360*D-a)**2+(y1-y2)**2
def star(i,H):return H[i][:2]

def angles(H):
    # Ascending angular cutoffs (in hundredths of a degree).
    grid=[60,80,100,115,125,140,165,195,230,290,370,450,500,600,800,1100,1400]
    V,eps=unit(H)
    error=3*(2*S*eps+eps*eps)
    limits=[trig(n*(D//100),False)for n in grid]
    mid=[(S-(a+b)//2)*S for a,b in limits]
    guard=error+S*max(b-a for a,b in limits)
    order=sorted((y,x,i)for i,(x,y,*_) in H.items())
    flat=[];small=[];buckets=[[]for _ in grid]
    margin=10**90;checked=0
    for p,(y,x,i)in enumerate(order):
        v=V[i]
        for q in range(p+1,len(order)):
            Y,X,j=order[q]
            if Y-y>14*D:break
            checked+=1
            d=sphere_code(v,V[j])
            idx=bisect.bisect_left(mid,d)
            if idx<len(grid):
                margin=min(margin,mid[idx]-d)
                buckets[idx].append((i,j))
                if idx<=3:small.append((d,min(i,j),max(i,j)))
            if idx>0:margin=min(margin,d-mid[idx-1])
            if Y-y<=115*(D//100):
                v2=flat_code(x,y,X,Y)
                if v2<=(115*(D//100))**2:flat.append((v2,min(i,j),max(i,j)))
    assert margin>guard
    small.sort();flat.sort()
    gap=min(b[0]-a[0] for a,b in zip(small,small[1:]))
    assert gap>2*error and small[0][0]>error
    proof=dict(scale=S,pi=[PL,PU],coordinate_error_units=eps,dot_error=error,
       threshold_error=guard,min_threshold_separation=margin,min_event_separation=gap,
       pairs_examined=checked,within_14=sum(map(len,buckets)),sphere115=len(small),flat115=len(flat))
    return flat,small,grid,buckets,mid,proof

def classification(I,E,R,k):
    # Starting a cluster at the smallest unvisited core HIP, border to first.
    N={i:[i] for i in I}
    for d,i,j in E:
        if d>R:break
        if i in N and j in N:
            N[i].append(j);N[j].append(i)
    K={i for i in I if len(N[i])>=k}
    todo=set(K);parts=[];border=[];seen=set();claims=defaultdict(list)
    while todo:
        i=min(todo)
        C={i};work=[i];todo.remove(i)
        while work:
            for j in N[work.pop()]:
                if j in todo:
                    todo.remove(j);work.append(j);C.add(j)
        touch={x for j in C for x in N[j]}
        for j in touch:claims[j].append(len(parts)+1)
        parts.append(sorted(C));border.append(sorted(touch-C-seen));seen.update(touch)
    sets=[sorted(a+b) for a,b in zip(parts,border)]
    return dict(ncore=len(K),n=len(seen),nsets=len(sets),groups=sets,core=parts,
            ties={i:l for i,l in claims.items()if len(l)>1})
def arrival(I,E,k):
    # d(i,j) = distance code, r_i = k-th nearest code including the point.
    # First inclusion of j occurs at min_i max(r_i,d(i,j)).
    L={i:[(0,i)] for i in I}
    for d,i,j in E:
        if i in L and j in L:
            L[i].append((d,j));L[j].append((d,i))
    out={}
    for i,V in L.items():
        if len(V)<k:continue
        r,a=V[k-1]
        for d,j in V:
            v=max(r,d);who=(i,a if d<r else j)
            if j not in out or out[j][0]>v:out[j]=(v,*sorted(who))
    return out

def envelope(A,low,high,edges,k):
    # Lower bound on the loss for every retained set between low and high.
    # Misses even with high are unavoidable. Extras already in low are too.
    assert low<=high
    L=arrival(low,edges,k)
    U=L if low==high else arrival(high,edges,k)
    changes=defaultdict(lambda:[0,0])
    for j,(v,*_)in U.items():
        if j in A:changes[v][0]+=1
    for j,(v,*_)in L.items():
        if j not in A:changes[v][1]+=1
    missing=len(A);extra=0
    out=[]
    for v in sorted(changes):
        a,b=changes[v];missing-=a;extra+=b
        out.append((v,missing+extra,missing,extra))
    return out

def large_k(A,dec,J,grid,buckets):
    # Spherical membership is monotone in the input set and in radius.
    # For a fixed radius the greatest k admitting j equals the largest
    # closed-neighborhood size of a center adjacent to j.
    def numbers(sets,N,good):
        result=[]
        for j in sets:
            if (j in A)==good:result.append(max(len(N[i]) for i in N[j]))
        return sorted(result,reverse=True)
    N0={i:[i] for i in dec};N1={i:[i] for i in J}
    start=11
    proof=[]
    for r,new in zip(grid,buckets):
        for i,j in new:
            N1[i].append(j);N1[j].append(i)
            if i in dec and j in dec:N0[i].append(j);N0[j].append(i)
        if r<115:continue
        selected=numbers(J,N1,True)
        excluded=numbers(dec,N0,False)
        assert len(selected)==406
        end=excluded[86]
        miss=sum(j<start for j in selected)
        extra=sum(j>=end for j in excluded)
        assert start<=end and miss>=87 and extra>=87
        proof.append(dict(eps=r/100,first=start,last=end,miss_at_least=miss,extra_at_least=extra))
        start=end+1
    assert start>492
    return proof
def event_key(E):return {d:(i,j) for d,i,j in E}
def ranges(rec,events,lower,to_angle):
    res=[]
    for (v,x,y,z),(w,*_) in zip(rec,rec[1:]):
        if x==lower:
            res.append(dict(missed=y,extra=z,left=to_angle(v),right=to_angle(w),
                        pair_enter=events.get(v),pair_leave=events.get(w)))
    return res
def optimize(A,dec,fl,J,E,grid,buckets):
    cap=large_k(A,dec,J,grid,buckets)
    events=event_key(E)
    assert len(events)==len(E)
    cases={'frozen':(fl,fl),'no34371':(dec,J-{34371}),'with34371':(dec|{34371},J),
           'strict':(dec,dec),'optimized':(dec|{34371},dec|{34371})}
    ans={}
    for key,(I,U) in cases.items():
        out=[]
        for k in range(1,11):
            T=envelope(A,I,U,E,k)
            # The smallest positive event need not be zero. Before it all
            # original 406 would be missed. For k=1 all input points enter at 0.
            lost=min(n for _,n,_,_ in T)
            assert T[-1][-1]>=87
            out.append([k,lost,T])
        best=min(n for k,n,T in out)
        spans={k:ranges(T,events,best,as_angle)for k,n,T in out if n==best}
        assert set(spans)=={7} and best==(86 if key=='frozen' else 82)
        ans[key]=dict(best=best,loss=[n for _,n,_ in out],intervals=spans)
    assert len(ans['frozen']['intervals'][7])==2
    return dict(cases=ans,large=cap)

def flat_match(H,I,Y,E):
    A=set(sum(Y,[]));win=arrival(I,E,6)
    low,p=max((win[i][0],i) for i in A)
    high,t=min((v[0],i) for i,v in win.items() if i not in A)
    assert low<=(80*D//100)**2<high
    ev=[d for d,i,j in E if i in I and j in I and low<=d<high]
    assert all(classification(I,E,d,6)['groups']==Y for d in ev)
    for k in range(1,6):
        Z=envelope(A,I,I,E,k)
        assert min(s[1] for s in Z)>0 and Z[-1][-1]>0
    # To cover HIP 23279, a core can use only catalogued neighbors.
    def sq(i,j):return flat_code(*H[i][:2],*H[j][:2])
    potential=[]
    for i in A:
        first=min(sq(i,j)for j in I-A)
        if sq(i,23279)<first:
            cnt=sum(sq(i,j)<first for j in A)
            potential.append((i,cnt))
    assert len(potential)==6 and max(z[1] for z in potential)==6
    def label(v):return math.sqrt(v)/D
    return dict(left=label(low),right=label(high),point_in=p,point_out=t,pair_in=win[p][1:],pair_out=win[t][1:],
        exact_squared=[low,high],events=len(ev),k7_block=sorted(potential))
def count_models(dec,fl,J,flat,small,Y,best):
    A=set(sum(Y,[]));one=34371
    ties=J-dec
    assert set(A&ties)=={one}
    def model(I):return classification(I,flat,(80*D//100)**2,6)
    lo=model(dec|{one});hi=model(J-{17489,37653})
    assert lo==hi==model(fl) and lo['groups']==Y
    for i in [17489,37653]:assert i in sum(model(dec|{i})['groups'],[])
    # Each level set of the best error is a union of the two same intervals.
    spans=best['cases']['frozen']['intervals'][7]
    ref=[(v['pair_enter'],v['pair_leave'])for v in spans]
    for item in best['cases'].values():
        assert [(v['pair_enter'],v['pair_leave'])for v in item['intervals'][7]]==ref
    dmap={(i,j):d for d,i,j in small}
    for ip,op in ref:
        left,right=dmap[ip],dmap[op]
        # Test all simultaneous choices by their two inclusion extremes.
        for mandatory in [set(),{one}]:
            lo=dec|mandatory
            hi=(J-{17489,39431,one})|mandatory
            def inc(I,e):return {v for v,(d,*_) in arrival(I,small,7).items() if d<e}
            low=inc(lo,left+1);full=inc(hi,right)
            assert low==full and len(A^low)==82
            assert inc((J-{one})|mandatory,right)&A==low&A
            for z in [17489,39431]:assert inc(lo|{z},left+1)-low-A
    return dict(flat_count=math.comb(46,16),flat_force_in=[one],flat_force_out=[17489,37653],
        spherical_min82=math.comb(47,17),spherical_force_out=[17489,39431],both=math.comb(45,16))
def detail(H,dec,fl,J,flat,small,grid,mid,Y):
    def run(I,idx,es,sphere):
        a=grid.index(idx)
        return classification(I,es,mid[a] if sphere else (idx*D//100)**2,6)
    sample={}
    for key,I in [('strict',dec),('binary64',fl),('inclusive',J)]:
        rec={}
        for d in (60,80,100):
            for label,es,sph in [('P',flat,False),('S',small,True)]:
                g=run(I,d,es,sph)
                rec[label+str(d)]=dict(n=g['n'],core=g['ncore'],groups=g['nsets'],shared=len(g['ties']))
        sample[key]=rec
    F=run(fl,80,flat,False);G=run(fl,80,small,True)
    assert F['groups']==Y and (G['nsets'],G['n'])==(47,540)
    A=set(sum(Y,[]));L=set(sum(G['groups'],[]))
    assert A<=L
    # Core components are nested when replacing chart distance by angle.
    cross=[]
    for i,g in enumerate(G['core'],1):
        old=[j for j,f in enumerate(F['core'],1) if set(f)&set(g)]
        assert all(set(F['core'][j-1])<=set(g) for j in old)
        cross.append(old)
    assert sorted(sum(cross,[]))==list(range(1,36))
    assert sum(not v for v in cross)==15
    assert [v for v in cross if len(v)>1]==[[10,11],[26,28,29]]
    # Freeze the largest untrimmed spherical set not exceeding 406, earliest event.
    activ=Counter(x[0] for x in arrival(fl,small,6).values())
    stage=0;dstar=None
    for v,n in sorted(activ.items()):
        if stage+n>406:break
        dstar=v;stage+=n
    Gcap=classification(fl,small,dstar,6)
    assert Gcap['n']==stage
    part6=run(fl,60,flat,False);part10=run(fl,100,flat,False)
    return dict(metrics=sample,P=F,S=G,S406=Gcap,cross=cross,P60=part6,P100=part10,
                budget=dict(count=stage,next_count=stage+n,r=as_angle(dstar),pair=event_key(small)[dstar]))
def confirm(got,expected):
    # Only decimal labels (not event keys, memberships or discrete counts) are approximate.
    def same(z,x):
        if isinstance(x,float):
            assert isinstance(z,float) and math.isclose(z,x,abs_tol=1e-8,rel_tol=1e-13),(z,x)
        elif isinstance(x,list):
            assert type(z)==list and len(x)==len(z)
            for a,b in zip(z,x):same(a,b)
        elif isinstance(x,dict):
            assert x.keys()==z.keys()
            for k in x:same(z[k],x[k])
        else:assert type(z)==type(x) and z==x,(z,x)
    same(json.loads(json.dumps(got)),expected)
def verify(data):
    H=raw(data/'nasa-main.tdat.gz')
    Y=catalogue(data);A=set(sum(Y,[]))
    dec,fl,J=inputs(H)
    flat,small,grid,buckets,mid,proof=angles(H)
    opt=optimize(A,dec,fl,J,small,grid,buckets)
    matched=flat_match(H,fl,Y,flat)
    counts=count_models(dec,fl,J,flat,small,Y,opt)
    samples=detail(H,dec,fl,J,flat,small,grid,mid,Y)
    return dict(angular=proof,chart=matched,bounds=opt,counts=counts,groups=samples)
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    directory=Path(sys.argv[1]) if len(sys.argv)>1 else here/'data'
    result=verify(directory)
    expected=load(directory/'sky-results.json')
    confirm(result,expected)
    print('PASS Hipparcos',result['counts'],result['groups']['budget'])
