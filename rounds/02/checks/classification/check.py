from pathlib import Path
import sys,hashlib,json
root=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError("Do not run with -O")
sys.path[:0]=[str(root),str(root/'field')]
def readjson(p):return json.loads(p.read_bytes())
from common import r
import results,probe_result,paired,rates,whole,cases,exhaust,inverse,test_concentration,mean,history,concentration
a=r/'field';b=r/'transfer'
def same(x,p):
    v=json.loads(json.dumps(concentration.asjson(x)))
    assert v==readjson(p),p
    print('PASS',p.parent.name,p.name,flush=True)
def run():
    k,rows,tab=results.analyze()
    assert len(rows)==426 and len(tab)==80
    same(k,a/'results.json')
    k,rows,tab=probe_result.report()
    assert len(rows)==240 and len(tab)==11
    same(k,b/'results.json')
    same(paired.run(),b/'paired.json')
    same(whole.run(),b/'whole.json')
    same(rates.run(),b/'rates.json')
    X=readjson(a/'examples.json')
    same(cases.run(X),a/'example_results.json')
    if '--quick' in sys.argv:return
    same(mean.run(X),a/'mean.json')
    v=history.trace()
    v['fill'],v['mc']=history.bounds()
    v['critical']=history.critical()
    v['common641']=history.common641()
    same(history.serial(v),a/'history.json')
    same(exhaust.run(),a/'bounds.json')
    same(inverse.test(),a/'inverse.json')
    same(test_concentration.run(),a/'concentration_test.json')
run()
