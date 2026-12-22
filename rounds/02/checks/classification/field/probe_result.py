"""Open only after locking labels. Both views keep all records and original budgets."""
from pathlib import Path
from fractions import Fraction as F
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from probe_labels import *
from proxy import ranking
def inputs():
    def verify(file,aliases=None):
        d=load(B/file)
        for k,v in d.get('files',{}).items():
            # Keep the original digest of the undistributed caption index.
            if (file,k)==('rank.lock.json','read.json'):continue
            assert sha(B/k)==v,(file,k)
        if isinstance(d.get('code'),dict):
            for k,v in d['code'].items():assert sha(w/k)==v,(file,k)
        for k,t in (aliases or {}).items():assert d[k]==sha(t),k
        return d
    l=verify('labels.lock.json');rk=verify('rank.lock.json');rt=verify('retry.lock.json',{'code':w/'field/probe_sensitivity.py'})
    p=verify('pool.lock.json',{'pool':B/'pool.json','flow':B/'flow.json'})
    s=verify('start.json',{'protocol':B/'protocol.md'})
    verify('retry-plan.lock.json',{'plan':B/'retry-plan.md','code':w/'field/probe_retry.py','start':B/'start.json'})
    assert s['at']<=p['at']<=rk['at']<=rt['at']<=l['at']
    mat={q['id']:q for q in load(B/'matrix.json')}
    data=load(B/'labels.json');labels={q['id']:q for q in data}
    assert len(labels)==len(data)==len(pool)==240
    assert set(mat)=={k for k,v in labels.items()if v['M']}
    for k,v in mat.items():
        assert all(labels[k][q]==u for q,u in analyze(v).items())
    return mat,labels
def score(mat,labels,name):
    data=load(B/f'features{name}.json')
    ranks=load(B/f'rank{name}.json')
    assert ranks==ranking(list(pool.values()),data)
    get={q['id']:q for q in load(B/f'retrieval{name}.json')}
    ids=[q['id']for q in pool.values()]
    period={q['id']:q['period']for q in pool.values()}
    readok={i for i in ids if get[i]['digest']}
    assert readok=={i for i in ids if labels[i]['source'] in (['primary','retry']if name else ['primary'])}
    assert all(get[i]['digest']==labels[i]['hash']for i in readok)
    M=set(mat)&readok;Q={k for k in M if labels[k]['Q']}
    extras=analyze({**mat['J061'],'printed_k':'0.90'})
    Qa=Q|({'J061'}if 'J061'in M and extras['Q'] else set())
    E={k for k in M if labels[k]['oe']or labels[k]['ke']}
    kinds='TSGWA'
    R={k:{i for i in ids if ranks[i][k]<=4}for k in kinds}
    assert all(len(q)==12 for q in R.values())
    A={i for i in ids if data[i]['A']>=100}
    def cnt(selection):
        return dict(n=len(selection),texts=len(readok&selection),M=len(M&selection),Q=len(Q&selection),
           Qa=len(Qa&selection),half=len(E&selection),alert=len(A&selection),ids=sorted(selection)if len(selection)<65 else [],
           matches=sorted(M&selection),leads=sorted(Q&selection))
    groups=[]
    for p in [1,2,3,0]:
        I={i for i in ids if p==0 or period[i]==p}
        U=set().union(*R.values())&I
        groups.append(dict(block=p,all=cnt(I),arms={q:cnt(R[q]&I)for q in kinds},union=cnt(U),outside=cnt(I-U),
          alerts=cnt(I&A)))
    result=dict(blocks=groups,overlap={a+b:len(R[a]&R[b])for a in kinds for b in kinds if a!=b},
       half=sorted(E),alerts={i:data[i]for i in sorted(A)},sensitivity=extras)
    return result,ranks,R,A,data,readok

def report():
    mat,labels=inputs()
    tables=[]
    for v in pool.values():
        q=labels[v['id']];i=v['id']
        tables.append(dict(id=i,block=v['period'],doi=v['doi'],day=v['day'],name=v['name'],
            pmc=v['pmc'],view=q['source'],tables=q['tables'],reason=q['reason'],
            M=q['M'],Q=q['Q'],which=q.get('flagsQ','')))
    out={}
    for name,view in [('','first'),('2','sensitivity')]:
        res,pos,rset,alert,feat,ro=score(mat,labels,name)
        for z in tables:
            i=z['id']
            z[view+'_text']=int(i in ro)
            z[view+'_members']=''.join(k for k in 'TSGWA'if i in rset[k])
            for k in 'TSGWA':z[view+'_'+k]=pos[i][k]
            z[view+'_alert']=int(i in alert)
        res['curves']={str(size):{k:[sum(pos[i][k]<=size and i in ro for i in mat if labels[i][q]) for q in ['M','Q']]for k in 'TSGWA'}for size in [1,2,3,4,5,6,8,10,12,16,20]}
        res['seats']={k:sorted(v)for k,v in rset.items()}
        out[view]=res
    details=[]
    for i,z in mat.items():
        arc=labels[i]
        details.append(dict(id=i,doi=pool[int(i[1:])]['doi'],table=z['table'],source=arc['source'],
           n=z['N'],correct=z['D'],k=len(z['matrix']),oa=z['printed_oa'],computed_oa=float(F(z['computed_oa'])),
           kappa=z['printed_k'],computed_kappa=float(F(z['computed_k'])),
           badrows=str(z['bad_rows']),badcols=str(z['bad_cols']),flag=arc['flagsQ'],Q=arc['Q'],
           cells=' / '.join(' '.join(map(str,q))for q in z['matrix']),reason=arc['reason']))
    return out,tables,details
if __name__=='__main__':
    out,rows,details=report()
    dump(B/'results.json',out)
    table(o/'再留出240篇.csv',rows)
    table(o/'再留出11表.csv',details)
    for q,v in out.items():
        print(q,v['curves']['4'],v['blocks'][-1]['all']['n'])
