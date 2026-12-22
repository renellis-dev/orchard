"""Unblinded analysis. Original aliases, scores, judgments and extraction
positions are immutable inputs. Produces per-item tables without re-labelling.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import r,w,o,sha,read,load,dump,table,itertools,Counter,datetime,math
from field_scope import ranks,h
from bounds import F,calc,cell,box
from concentration import asjson

B=r/'field'
arms='TSC'
def validate():
    lock=load(B/'labels.lock.json')
    start=load(B/'start.json')
    assert sha(B/'protocol.md')==start['protocol']
    assert sha(w/'field_scope.py')==start['scope']
    assert all(sha(w/f)==s for f,s in lock['code'].items())
    # The public package omits the raw caption index. Keep its original digest.
    assert 'blind.json' in lock['files']
    assert all(sha(B/f)==s for f,s in lock['files'].items() if f!='blind.json')
    fr=load(B/'rank.lock.json');pop=load(B/'population.lock.json')
    assert pop['sha']==sha(B/'population.json') and pop['flow']==sha(B/'flow.json')
    assert fr['scores']==sha(B/'rank.json') and fr['terms']==sha(B/'terms.json') and fr['access']==sha(B/'retrieval.json')
    assert start['utc']<=pop['at']<fr['at']<lock['at']
    pool=load(B/'population.json');labs=load(B/'labels.json')
    ranks0=load(B/'rank.json');terms=load(B/'terms.json');feat=load(B/'features.json')
    Q={a['id']:{**a,**b,**c} for a,b,c in zip(pool,labs,ranks0,strict=True)}
    assert all(a['id']==b['id']==c['id']for a,b,c in zip(pool,labs,ranks0))
    assert all(terms[i]==feat[i]['seen'] for i in Q)
    assert len(Q)==426==len(set(t['doi']for t in Q.values()))==len(set(t['pmc']for t in Q.values()))
    assert set(Q)==set(terms)==set(feat)
    raw={k:feat[k].get('raw',[-1,-1])for k in Q}
    assert ranks(pool,raw)==ranks0
    return Q,pool,terms,feat

def matrix_table(samples):
    out=[]
    for u in samples:
        x=u['matrix'];k=len(x)
        n,d,s,p,kap=calc(x)
        assert (n,d,s,p,kap)==(u['N'],u['D'],u['S'],F(u['computed_oa']),F(u['computed_k']))
        op=u['printed_oa'];kp=u['printed_k']
        a=p
        if u['weights']:
            g=list(map(F,u['weights']))
            a=sum(w*F(x[j][j],sum(x[j]))for j,w in enumerate(g))/sum(g)
        assert a==F(u['comparison_oa'])
        def off(tok,f):
            if tok=='-':return None,None
            l,h=cell(tok)
            return f-(l+h)/2,(h-l)/2
        u0,v0=off(op,a);u1,v1=off(kp,kap)
        assert (None if u0 is None else abs(u0)<=v0)==u['oa_ok']
        assert (None if u1 is None else abs(u1)<=v1)==u['k_ok']
        err=[(abs(a1),b1)for a1,b1 in [(u0,v0),(u1,v1)]if a1 is not None]
        incompatible=(not box(k,*cell(op),*cell(kp))) if op!='-' and kp!='-' and not u['weights']else None
        diffs=lambda agg,j: [ix for ix,(t,z)in enumerate(zip(agg,u[j]),1)if t!=z]
        assert diffs(map(sum,x),'reported_rows')==u['bad_rows']
        assert diffs(map(sum,zip(*x)),'reported_cols')==u['bad_cols']
        def sign(q):return '' if q is None else int(q)
        out.append(dict(id=u['id'],ref=u['locator'],table=u['table'],where=u['tag'],K=k,N=n,D=d,S=s,
            printed_OA=op,OA=float(p),compare_OA=float(a),printed_k=kp,kappa=float(kap),
            OA_ok=sign(u['oa_ok']),k_ok=sign(u['k_ok']),pair_impossible=sign(incompatible),
            mismatch=int(any(aa>bb for aa,bb in err)),beyond_one_unit=int(any(aa>2*bb for aa,bb in err)),
            beyond_two_units=int(any(aa>4*bb for aa,bb in err)),gap_01=int(any(aa>F(1,100)for aa,bb in err)),
            large_mismatch=int(any(aa>F(1,100)and aa>bb for aa,bb in err)),
            rows_checked=int(bool(u['reported_rows'])),bad_rows=' '.join(map(str,u['bad_rows'])),
            cols_checked=int(bool(u['reported_cols'])),bad_cols=' '.join(map(str,u['bad_cols'])),
            corner=u['reported_corner'][0]if u['reported_corner']else'',
            corner_equals=('trace' if u['reported_corner']==[d] else 'N' if u['reported_corner']==[n]else 'other' if u['reported_corner'] else '')))
    return out

def analyze():
    Q,pool,terms,feat=validate()
    rows=matrix_table(load(B/'matrix.json'));by={t['id']:t for t in rows}
    y={i for i,t in Q.items()if t['matrix']}
    k0={i for i,t in Q.items()if t['adopt']}
    assert set(by)==y and len(y)==len(rows)==80 and len(k0)==207
    unknown={i for i,t in Q.items()if t['uncertain']}
    old={i for i,t in feat.items()if t['extra']}
    bad={i for i,z in by.items()if z['mismatch']}
    large={i for i,z in by.items()if z['large_mismatch']}
    imp={i for i,z in by.items()if z['pair_impossible']==1}
    rc={i for i,z in by.items()if z['bad_rows']or z['bad_cols']}
    public={'L045','L421'}
    strict_remove={'L194','L186','L418','L298','L106','L302','L318'}
    cited={i for i,t in Q.items() if t['adopt'] and '中位' in t['evidence']}
    def meta(a):
        return dict(n=len(a),m=len(a&y),k=len(a&k0),both=len(a&k0&y),mismatch=len(a&bad),large=len(a&large),
          impossible=len(a&imp),margins=len(a&rc),strict=len((a&y)-strict_remove),
          broad=len(a&(y|{'L009','L190'})),body_only=len((a&y)-old),k_broad=len(a&(k0|unknown)),
          k_without_median=len((a&k0)-cited))
    result={}
    def seats(L):
        return {i:v for i,v in L.items() if v<=4}
    def summary(L):
        a=set(seats(L));g=[a&set(t['id']for t in pool if t['period']==p)for p in range(1,7)]
        assert all(len(b)==4 for b in g)
        return dict(**meta(a),id=sorted(a),by_period=list(map(meta,g)),curve=[meta({i for i,t in L.items()if t<=n})for n in [1,2,3,4,5,6,8,10,12,16,20]])
    rankings={f:{i:t[f]for i,t in Q.items()}for f in arms}
    corrected=ranks(pool,{i:t['full']for i,t in feat.items()})
    rankings.update({f+'plus':{t['id']:t[f]for t in corrected}for f in arms})
    for j,k in enumerate(['numbers','phrase','phrase_caption','no_geometry','no_caption']):
        ranks1=ranks(pool,{i:[t['keys'][j],0]for i,t in feat.items()})
        rankings[k]={t['id']:t['T'] for t in ranks1}
    for k,l in rankings.items():result[k]=summary(l)
    top={k:set(result[k]['id'])for k in arms}
    joint=set.union(*top.values())
    intersections={f+g:meta(top[f]&top[g])for f,g in itertools.combinations(arms,2)}
    unique={k:meta(a-set.union(*(z for k1,z in top.items()if k1!=k)))for k,a in top.items()}
    again=ranks([t for t in pool if t['id']not in public],{i:v['raw']for i,v in Q.items()})
    assert all({t['id']for t in again if t[k]<=4}==top[k]for k in arms)
    def first(a):
        ids=sorted((Q[i]['day'],i)for i in a&k0)
        return ids[0] if ids else None
    def seen(v,limit):return bool(v and any(v[:limit]))
    def visibility(universe):
        out={}
        for j,key in enumerate(['title','abstract','full'],1):
            a={i for i in universe if seen(terms[i],j)}
            out[key]=dict(**meta(a),first=first(a),miss=len((universe&k0)-a))
        return out
    U=set(Q);V=visibility(U)
    dates=[datetime.date.fromisoformat(V[key]['first'][0])for key in ['full','abstract']]
    groups=[{i for i,t in Q.items()if t['period']==j} for j in range(1,7)]
    extra=load(B/'broad.json')
    n,d,s,p,kap=calc(extra['L009']);assert (n,d)==(600,430) and cell('71.7%')[0]<=p<=cell('71.7%')[1]
    a,b,c=map(list,zip(*extra['L190']))
    assert all(x>=z<=y for x,y,z in zip(a,b,c)) and sum(a)==sum(b)==100 and sum(c)==99
    assert a==[20]*5 and b==[20,20,19,21,20] and c==[20,20,19,20,20]
    def baseline(z):return sum(F(4*len(v&z),len(v))for v in groups)
    result0=dict(overall=meta(U),periods=[dict(**meta(v),visible=visibility(v))for v in groups],
       vis=V,difference_days=(dates[1]-dates[0]).days,uncertain=sorted(unknown),arms=result,overlap=intersections,
       union=meta(joint),outside=meta(U-joint),only=unique,retracted_removed=meta(U-public),
       float_subgroup=meta(old),strict_remove=sorted(strict_remove),mean_random=[baseline(y),baseline(k0)],
       counts={k:sum(x[k]for x in rows if x[k]!='')for k in ['mismatch','beyond_one_unit','beyond_two_units','gap_01','large_mismatch','rows_checked','cols_checked']},
       missing={k:sum(x[k]=='' for x in rows)for k in ['OA_ok','k_ok','pair_impossible']},
       rc=sorted(rc),imp=sorted(imp),large=sorted(large),bad=sorted(bad),
       failed={k:sum(x[k]==0 for x in rows)for k in ['OA_ok','k_ok']},
       bdiff=[i for i in Q if bool(feat[i]['expr'])!=seen(terms[i],3)],joint_labels=sorted(joint))
    ledger=[]
    for i,t in Q.items():
        assert all(x[:1]not in ('=','+','-','@','\n','\t','\r')for x in (t['name'],t['evidence'],t['note']))
        seen0=terms[i] or ['']*4
        ledger.append(dict(id=i,period=t['period'],day=t['day'],doi=t['doi'],pmc=t['pmc'],matrix=t['matrix'],reported_k=t['adopt'],
                 matrix_note=t['note'],k_note=t['evidence'],unclear=int(t['uncertain']),title_cue=seen0[0],abstract_cue=seen0[1],
                 body_cue=seen0[2],other_tables=feat[i]['extra'],**{k:z[i]for k,z in rankings.items()},
                 T_score=t['raw'][0],S_score=t['raw'][1],seats=''.join(k for k in arms if i in top[k]),
                 remove_sensitivity=int(i in public),title=t['name']))
    return result0,ledger,rows
if __name__=='__main__':
    R,ledger,out=analyze()
    dump(B/'results.json',asjson(R))
    table(o/'遥感426篇.csv',ledger)
    table(o/'遥感80表.csv',out)
    for k,z in R['arms'].items():print(k,*(z[v]for v in ['m','k','mismatch','large','impossible','strict','body_only','both']))
    print('OK',len(ledger),len(out))
