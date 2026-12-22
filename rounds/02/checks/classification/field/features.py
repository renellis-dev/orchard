"""After unmasking only. Check original raw scores and add ablations.
No frozen files are edited. Optional. Requires actual JATS for every record.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from screen import recover,parse_jats,A,B,load,sha,dump,plain,re
from field_scope import rankit,term,ranks
from bounds import calc

phrase=r'(?:confusion|error|contingency|classification|validation|accuracy|cross.tabulation) (?:matri|table)'
def inspect(path):
    d=parse_jats(path)
    if not d:return dict(n=0,extra=0,expr=0,keys=[-1,-1,-1,-1,-1],full=[-1,-1],seen=None)
    f=rankit(d)
    base=len(d['tables'])
    seen=[int(bool(re.search(term,plain(d[k])))) for k in ('title','abstract','body','refs')]
    g=rankit(dict(title='',abstract='',body='',refs='',tables=[dict(caption='',rows=t['rows'])for t in d['tables']]))[1]
    # Four descriptive comparators in addition to a pure geometry score
    # exact phrase count / phrases in captions + plain counts / S without integer geometry / S without captions
    ex=len(re.findall(r'(?:confusion|error) matri',plain(d['body'])))
    captions=sum(bool(re.search(phrase,plain(t['caption'])))for t in d['tables'])
    keys=[g,ex,ex+6*bool(captions),f[1]-g,f[1]-6*bool(captions)]
    d=recover(path,d)
    return dict(n=base,extra=len(d['tables'])-base,expr=int(bool(re.search(term,plain(d['body'])))),
             keys=keys,full=rankit(d),seen=seen,raw=f)

def extract():
    features={};scores=load(B/'rank.json');terms=load(B/'terms.json')
    for u,z in zip(load(B/'retrieval.json'),scores,strict=True):
        i=u['id'];p=A/(i+'.xml')
        assert i==z['id'] and sha(p)==u['digest']
        t=inspect(p)
        assert z['raw']==t.get('raw',[-1,-1]) and t['seen']==terms[i]
        features[i]=t
    assert scores==ranks(load(B/'population.json'),{k:t.get('raw',[-1,-1])for k,t in features.items()})
    assert sum(t['n']for t in features.values())==1899 and sum(t['extra']for t in features.values())==285
    print('original ratings reproduced',len(features))
    # One unlabeled-corner broad-inclusion check and the compressed table check
    c=recover(A/'L009.xml',parse_jats(A/'L009.xml'))['tables'][2]['rows']
    x=[[int(v)for v in rr[1:13]]for rr in c[1:13]]
    u=recover(A/'L190.xml',parse_jats(A/'L190.xml'))['tables'][5]['rows']
    v=[[int(w)for w in rr[1:4]]for rr in u[2:7]]
    print(calc(x),v)
    dump(B/'features.json',features)
    dump(B/'broad.json',dict(L009=x,L190=v))
if __name__=='__main__':extract()
