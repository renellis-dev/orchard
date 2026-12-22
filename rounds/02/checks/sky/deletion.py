"""Sensitivity of the S406 matching gain to deletion outside the reference A1 list."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sensitivity import *
def fmt(C):
    return [[k,v]for k,v in sorted(C.items())]
def run(d):
    H=raw(d/'nasa-main.tdat.gz')
    dec,I,J=inputs(H)
    A=set(sum(catalogue(d),[]))
    G=refs(d/'gaia.tsv')
    full,amb=censor(lookup(G,get_hip(d/'nasa-main.tdat.gz',J)),1,.5,False)
    assert amb['one_to_many']==amb['many_to_one']==0
    ref=set(full)
    assert len(ref&A)==94
    _,events,grid,_,mid,_=angles(H);cut=mid[grid.index(80)]
    E=[p for p in events if p[0]<=cut]
    cases=load(d/'sensitivity.json')['masks']
    lo=dec|{34371};hi=J-{17489,37653}
    B=set(load(d/'family.json')['removals']['stars'])
    assert B<=dec-A and len(B)==10
    assert all((i in B)==(j in B) for _,i,j in E if i in hi and j in hi)
    fixed=set(i for i in ref&I if full[i][2]=='IC_2602')
    assert len(fixed)==7 and fixed<=B
    def stats_set(V,links):
        # Work with the union of members. Connected components and tie order
        # cannot change this score.
        freq=defaultdict(lambda:[0,0])
        for i,(v,*_)in arrival(V,links,6).items():
            freq[v][0]+=1
            freq[v][1]+=i in ref
        n=h=0;last=None
        for t,(m,k) in sorted(freq.items()):
            if n+m>406:return n,h,last,n+m
            n+=m;h+=k;last=t
        raise AssertionError('cap not reached')
    rows=[]
    for record in cases['cases']:
        keep=set(record['keep']);V=lo|keep
        direct=V<=I<=hi-(set(cases['active'])-keep)
        U=set(sum(classification(V,E,cut,6)['groups'],[]))
        assert U==set(sum(classification(hi-(set(cases['active'])-keep),E,cut,6)['groups'],[]))
        links=[p for p in E if p[1]in U and p[2]in U]
        n,h,dstar,nxt=stats_set(U,links)
        assert h==record['budget']['score']['matched']
        Q=set(sum(classification(U,links,dstar,6)['groups'],[]))
        candidates=sorted(Q-A)
        if direct:
            assert h==99 and n==406 and len(candidates)==46
            assert stats_set(I,E)==(n,h,dstar,nxt)
        # At radius dstar only members of Q can matter, even after deletions.
        # Any star touching a current core was selected already.
        code={i:1<<j for j,i in enumerate(sorted(Q))}
        W=sum(code[i]for i in Q&ref)
        N=code.copy()
        for t,i,j in links:
            if t>dstar:break
            if i in Q and j in Q:N[i]|=code[j];N[j]|=code[i]
        C=[(code[i],v)for i,v in N.items() if v.bit_count()>=6 and v&W]
        def lower(S):
            live=~sum(code[i]for i in S);ans=0
            for i,v in C:
                if i&live and (v&live).bit_count()>=6:ans|=v
            return (ans&W&live).bit_count()
        assert lower(())==h
        hist=[];ties=[];worse=[]
        for k in [1,2,3]:
            F=Counter();obs=Counter()
            for subset in itertools.combinations(candidates,k):
                v=lower(subset);F[v]+=1
                if v<94 or (v==94 and direct):
                    n1,h1,d1,n2=stats_set(U-set(subset),links)
                    assert h1>=v
                    obs[h1]+=1
                    if h1<94:
                        assert len(subset)==3
                        worse.append([list(subset),h1,n1,as_angle(d1),n2])
                    if direct and h1==94:ties.append(list(subset))
            assert sum(F.values())==math.comb(len(candidates),k)
            if k<=2:assert min(F)>=94
            if direct and k<=2:assert min(F)>=95
            hist.append(dict(k=k,fixed=fmt(F),recomputed=fmt(obs)))
        # One explicit way to defeat the advantage. In masks with HIP 72592
        # the extra deletion is not itself a color tie.
        four=72592 in keep
        sample={52160,52293,52370}|({72332} if four else set())
        assert sample<=U-A and sample<=dec
        size,match,d1,nn=stats_set(U-sample,links)
        assert match<94 and bool(worse)==(not four)
        assert stats_set(V-sample,E)==stats_set((hi-(set(cases['active'])-keep))-sample,E)==(size,match,d1,nn)
        Wset=dict(subset=sorted(sample),size=size,hits=match,cut=as_angle(d1),next=nn)
        rows.append(dict(witness=Wset,minimum=len(sample),kept=record['keep'],frozen=direct,stars=n,hits=h,options=len(candidates),
                         lower_hist=hist,reversals=worse,ties=(ties if direct else None)))
    main=next(q for q in rows if q['frozen'])
    facts=[]
    assert len(main['reversals'])==6
    for subset,h,n,t1,nxt in main['reversals']:
        assert set(subset)<=B
        st,nc,_,jump=cap(I-set(subset),events,6)
        v=classification(I-set(subset),events,st,6)
        assert (nc,jump)==(n,nxt) and stats(v['groups'],full)['matched']==h
    for k in range(11):
        p=[stats_set(I-set(h),E) for h in itertools.combinations(sorted(B),k)]
        facts.append(dict(k=k,hits=fmt(Counter(row[1]for row in p)),size=sorted({row[0]for row in p})))
    dropped=[]
    for selected in [B,fixed]:
        st,n,_,jump=cap(I-selected,events,6)
        v=classification(I-selected,events,st,6)
        dropped.append(dict(excluded=sorted(selected),radius=as_angle(st),next=jump,score=stats(v['groups'],full)))
    return dict(cases=rows,component=facts,refit=dropped,possible_triples=math.comb(len(I-A),3))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    d=Path(sys.argv[1])if len(sys.argv)>1 else here/'data'
    out=run(d)
    confirm(out,load(d/'deletion.json'))
    print('PASS all outside-list deletions up to 3. Main triples:',out['possible_triples'])
