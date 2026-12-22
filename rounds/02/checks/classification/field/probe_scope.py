"""New, fully held-out waves. Does not read any arm-specific hits.
Execute this file once with 'acquire' to instantiate a NEW cohort only.
Reproduction of the archived cohort does not call network functions.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import *
import field_scope as f
from screen import parse_jats,recover,brief_table
from proxy import indicators,ranking
from concurrent.futures import ThreadPoolExecutor,as_completed

A=m/'transfer';B=r/'transfer'
queries=[f.query(2026,2026),
 'FIRST_PDATE:[2021-01-01 TO 2025-12-31] AND (TITLE_ABS:"vehicle classification" OR TITLE_ABS:"traffic sign" OR TITLE_ABS:"vehicle type" OR TITLE_ABS:"pavement distress") AND (TITLE_ABS:classif* OR TITLE_ABS:recogn*) AND OPEN_ACCESS:Y AND IN_EPMC:Y',
 'FIRST_PDATE:[2000-01-01 TO 2025-12-31] AND (TITLE_ABS:astronomy OR TITLE_ABS:galaxy OR TITLE_ABS:variable-star OR TITLE_ABS:quasar) AND (TITLE_ABS:classification OR TITLE_ABS:classifier OR TITLE_ABS:classifying) AND OPEN_ACCESS:Y AND IN_EPMC:Y']
files=['field_scope.py','field/proxy.py','field/screen.py','field/bounds.py','field/probe_scope.py']
def stamp():
    assert not (B/'start.json').exists()
    dump(B/'start.json',dict(at=now(),queries=queries,protocol=sha(B/'protocol.md'),code={i:sha(w/i)for i in files}))
def check():
    d=load(B/'start.json')
    assert d['protocol']==sha(B/'protocol.md') and all(sha(w/i)==s for i,s in d['code'].items())
    return d

def cohort():
    ids,names,pm=f.excluded()
    for x in load(r/'field/population.json'):
        ids.add(x['doi']);names.add(f.key(x['name']));pm.add(x['pmc'])
    for x in load(r/'astro/candidates.json'):names.add(f.key(x['title']))
    for q in range(1,7):
        for x in load(m/'field'/f'era{q}.json')['resultList']['result']:
            ids.add(x.get('doi','').strip().lower());names.add(f.key(x.get('title','')));pm.add(x.get('pmcid',''))
    out=[];flow=[]
    for j,q in enumerate(queries,1):
        path=A/f'set{j}.json';url=f.api+'search?'+f.parse.urlencode(dict(query=q,resultType='lite',pageSize=1000,format='json'))
        result=f.fetch(url,path);assert path.exists(),result
        data=load(path);items=data['resultList']['result'];assert data['hitCount']==len(items)
        counts=Counter()
        for t in sorted(items,key=lambda a:(a.get('firstPublicationDate',''),a.get('pmcid',''),a.get('doi',''))):
            doi=t.get('doi','').lower().strip();pmc=t.get('pmcid','');ti=t.get('title','');nt=f.key(ti);day=t.get('firstPublicationDate','')
            if not (doi and re.fullmatch(r'10\.\d+/\S+',doi)and re.fullmatch(r'PMC\d+',pmc)and nt and re.fullmatch(r'\d{4}-\d\d-\d\d',day)):
                counts['fields']+=1;continue
            if day>'2026-12-21':
                counts['future']+=1;continue
            if doi in ids or nt in names or pmc in pm:
                counts['overlap']+=1;continue
            ids.add(doi);names.add(nt);pm.add(pmc);counts['taken']+=1
            out.append(dict(period=j,doi=doi,pmc=pmc,name=ti,day=day))
        flow.append(dict(period=j,total=len(items),counts=dict(counts),url=url,digest=sha(path)))
        print('flow',j,len(items),dict(counts));time.sleep(.9)
    pool=[dict(id=f'J{i:03}',**v) for i,v in enumerate(sorted(out,key=lambda x:f.h('transfer',x['doi'])),1)]
    dump(B/'pool.json',pool);dump(B/'flow.json',flow)
    dump(B/'pool.lock.json',dict(at=now(),pool=sha(B/'pool.json'),flow=sha(B/'flow.json')))
    return pool

def get(t):
    p=A/(t['id']+'.xml');url=f.api+t['pmc']+'/fullTextXML'
    start=now();result=f.fetch(url,p)
    if result!='cache':time.sleep(1.35)
    return dict(id=t['id'],url=url,start=start,end=now(),result=result,digest=sha(p)if p.exists()else '')

def collect(pool):
    rec=[]
    with ThreadPoolExecutor(max_workers=2) as threads:
        for u in as_completed([threads.submit(get,v) for v in pool]):
            rec.append(u.result())
            if len(rec)%25==0:
                print('obtained',len(rec),Counter(t['result']for t in rec))
                dump(B/'progress.json',rec)
    retr=sorted(rec,key=lambda x:x['id'])
    dump(B/'retrieval.json',retr)
    return retr

def ensure(pool,retr):
    assert all(t['id']==v['id'] for t,v in zip(pool,retr,strict=True))
    values={};meta={}
    for t in retr:
        i=t['id'];p=A/(i+'.xml')
        assert (sha(p)if p.exists()else '')==t['digest']
        d=recover(p,parse_jats(p)) if t['digest'] else None
        values[i]=indicators(d)
        if d:
            dump(A/'blind'/(i+'.json'),d)
            meta[i]=dict(tables=[brief_table(z)for z in d['tables']],name=d['title'],sha=sha(A/'blind'/(i+'.json')))
        else:meta[i]=None
    dump(B/'features.json',values);dump(B/'rank.json',ranking(pool,values))
    dump(B/'read.json',meta)
    dump(B/'rank.lock.json',dict(at=now(),files={i:sha(B/i)for i in ['start.json','pool.lock.json','retrieval.json','features.json','rank.json','read.json']}))
    print('sealed',len(pool),sum(v is not None for v in meta.values()),sum(len(v['tables'])for v in meta.values()if v))

def main():
    assert sys.argv[1:] == ['acquire']
    assert not (B/'rank.lock.json').exists()
    if not (B/'start.json').exists():stamp()
    check()
    pool=load(B/'pool.json') if (B/'pool.lock.json').exists()else cohort()
    retr=load(B/'retrieval.json')if (B/'retrieval.json').exists()else collect(pool)
    ensure(pool,retr)
if __name__=='__main__':main()
