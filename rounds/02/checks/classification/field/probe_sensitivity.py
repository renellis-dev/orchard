"""Second, archived view with timeout replacement. Only the frozen scorer runs."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from probe_scope import *
def make():
    plan=load(B/'retry-plan.lock.json')
    assert sha(B/'retry-plan.md')==plan['plan'] and sha(w/'field/probe_retry.py')==plan['code'] and sha(B/'start.json')==plan['start']
    assert not (B/'retry.lock.json').exists()
    attempts={z['id']:z for z in map(load,sorted((B/'retry').glob('J???.json')))}
    main=load(B/'retrieval.json')
    assert {z['id']for z in main if 'timed out'in z['result'].lower()}==set(attempts)
    frame=load(B/'pool.json')
    allrows=[];scores={}
    for v in main:
        i=v['id'];base=A/(i+'.xml')
        if i in attempts:
            z=attempts[i]
            assert v['url']==z['url'] and z['start']>=v['end'] and v['result']==z['first_result'] and not v['digest']
            base=A/'retry'/(i+'.xml');v=z
        assert v['digest']==(sha(base)if base.exists()else '')
        d=recover(base,parse_jats(base)) if base.exists()else None
        scores[i]=indicators(d);allrows.append(v)
    dump(B/'attempts.json',attempts)
    dump(B/'retrieval2.json',allrows);dump(B/'features2.json',scores)
    dump(B/'rank2.json',ranking(frame,scores))
    dump(B/'retry.lock.json',dict(at=now(),files={i:sha(B/i)for i in ['attempts.json','rank.lock.json','retrieval2.json','features2.json','rank2.json','retry-plan.lock.json']},
         code=sha(Path(__file__).resolve())))
    print('sealed',len(attempts),len(allrows),sum(bool(z['digest'])for z in allrows))
if __name__=='__main__':make()
