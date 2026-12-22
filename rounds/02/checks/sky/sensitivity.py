"""Post-hoc sensitivity analysis. Exhaustive on the specified finite ambiguities."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from gaia_verify import *
def stats(C,ref):
    z=score(C,ref)
    z.pop('individual')
    return z
def difference(P,Q):
    return {k:Q[k]-P[k]for k in Q}
def assign_order(model,ref):
    shared={int(i):v for i,v in model['ties'].items()}
    indices=sorted(set(sum(shared.values(),[])))
    groups=model['groups']
    possibilities={}
    for perm in itertools.permutations(indices):
        key=tuple(next(c for c in perm if c in h)for h in shared.values())
        if key in possibilities:continue
        V=[set(a)-set(shared) for a in groups]
        for i,c in zip(shared,key):V[c-1].add(i)
        possibilities[key]=dict(order=perm,selection=list(key),score=stats(V,ref))
    return dict(shared=list(shared),alternates=list(possibilities.values()))
def paired(report,ref):
    def pair(X):
        p,b=[stats(report[k]['groups'],X)for k in ('P','S406')]
        return dict(P=p,S406=b,delta=difference(p,b))
    initial=pair(ref)
    values=sorted({(entry[1],entry[2])for v in ['P','S406'] for i in sum(report[v]['groups'],[]) if (entry:=ref.get(i))})
    leave=[]
    for idx,name in values:
        z=pair({i:x for i,x in ref.items() if x[1]!=idx})
        leave.append(dict(id=idx,name=name,**z))
    influential=[x for x in leave if x['delta']['matched']<=0]
    assert [v['name']for v in influential]==['IC_2602']
    assert influential[0]['delta']['same']==-1
    return dict(all=initial,remove_one=leave)
def cap(I,E,k):
    freq=Counter(u[0]for u in arrival(I,E,k).values())
    n=0;last=None
    for key,count in sorted(freq.items()):
        if n+count>406:
            return (last,n,key,n+count)
        last=key;n+=count
    raise ValueError('insufficient edge set')
def ties(H,E,cut,ref,report,A):
    # A1 at .8 fixes one ambiguous row as in and two as out, leaving 16 of 46 to choose.
    dec,I,J=inputs(H)
    lo=dec|{34371};hi=J-{17489,37653}
    assert lo<=I<=hi and len(hi-lo)==46
    # No point outside P(high,r_max) can affect the output for a lower
    # radius or smaller input. If counting it made a point core, it
    # itself would be assigned to that core. The cap cuts occur before r_max.
    assert cap(lo,E,6)[2]<=cut
    full=classification(hi,E,cut,6)
    active=sorted(set(sum(full['groups'],[]))-lo)
    assert active==[39431,55181,72592]
    events=event_key(E)
    cases=[]
    base=stats(report['P']['groups'],ref)
    for pick in itertools.product([0,1],repeat=len(active)):
        kept={i for i,b in zip(active,pick) if b}
        lower=lo|kept;upper=hi-(set(active)-kept)
        h,n,next_,jump=cap(lower,E,6)
        assert (h,n,next_,jump)==cap(upper,E,6) and h<=cut
        result={}
        for name,d in [('same_radius',cut),('budget',h)]:
            a=classification(lower,E,d,6)
            assert a==classification(upper,E,d,6)
            if lower<=I<=upper:
                assert a==report['S' if name=='same_radius' else 'S406']
            v=stats(a['groups'],ref)
            masked=stats(a['groups'],{i:s for i,s in ref.items()if s[2]!='IC_2602'})
            result[name]=dict(cores=a['ncore'],score=v,drop_IC_2602=masked,
                    difference=difference(base,v),shared=sorted(a['ties']))
        nr=math.comb(46-len(active),16-len(kept))
        cases.append(dict(keep=sorted(kept),input_count=nr,r=as_angle(h),pair=events[h],n=n,next=jump,**result))
    assert sum(e['input_count']for e in cases)==math.comb(46,16)
    return dict(active=active,cases=cases)
def run(data):
    H=raw(data/'nasa-main.tdat.gz')
    dec,I,J=inputs(H)
    Y=catalogue(data)
    flat,E,grid,buckets,mid,proof=angles(H)
    A=set(sum(Y,[]))
    G=refs(data/'gaia.tsv')
    rawhits=lookup(G,get_hip(data/'nasa-main.tdat.gz',J))
    # Check that enlarging the input does not change uniqueness for existing stars.
    ref,amb=censor(rawhits,1,.5,False)
    assert amb['many_to_one']==amb['one_to_many']==0
    old=load(data/'gaia-results.json')['profiles']['main']['matches']
    assert {str(i):list(row[1:])for i,row in ref.items()if i in I}=={i:row[1:]for i,row in old.items()}
    orig=load(data/'sky-results.json')['groups']
    # Normalize integer keys in the saved classification dicts.
    for key in ('P','S','S406'):
        orig[key]['ties']={int(i):v for i,v in orig[key]['ties'].items()}
    base=paired(orig,ref)
    shared={key:assign_order(orig[key],ref)for key in ('P','S406','S')}
    masks=ties(H,E,mid[grid.index(80)],ref,orig,A)
    return dict(jack=base,order=shared,masks=masks,all_ref=len(ref))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    d=Path(sys.argv[1])if len(sys.argv)>1 else here/'data'
    z=run(d);expected=load(d/'sensitivity.json')
    confirm(z,expected)
    print('PASS label exclusion, border assignments and',len(z['masks']['cases']),'compressed classes')
