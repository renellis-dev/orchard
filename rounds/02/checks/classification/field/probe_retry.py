"""A one-off longer-timeout retry for archive read timeouts, using exactly
the same URLs. Never overwrites the original blind set or locked ranks."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from probe_scope import *
import urllib.request,urllib.error
from xml.etree import ElementTree as et

def retries(path,limit=None):
    path=B/path
    before=load(path)
    index={x['id']:x for x in load(B/'pool.json')}
    out=[]
    archive=A/'retry'
    for v in before:
        if 'timeout' not in v['result'].lower() and 'timed out'not in v['result'].lower():continue
        i=v['id']
        p=archive/(i+'.xml')
        q=B/'retry'/(i+'.json')
        if p.exists()or q.exists():continue
        if limit is not None and len(out)>=limit:break
        url=v['url']
        assert url==f.api+index[i]['pmc']+'/fullTextXML'
        stamp=now()
        try:
            req=urllib.request.Request(url,headers={'User-Agent':'Orchard/0.2, research audit, public records'})
            with urllib.request.urlopen(req,timeout=115) as u:
                data=u.read(12000001)
                if len(data)>12000000:raise ValueError('size')
                if et.fromstring(data).tag.split('}')[-1]not in ('article','articles'):raise ValueError('XML')
                save(p,data)
            status='ok'
        except Exception as e:status=repr(e)[:150]
        entry=dict(id=i,url=url,first_result=v['result'],start=stamp,end=now(),result=status,digest=sha(p)if p.exists()else '')
        dump(q,entry);out.append(entry)
        print(i,stamp[11:19],now()[11:19],status)
        if '429' in status or '403' in status:break
        time.sleep(2)
if __name__=='__main__':
    retries(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else None)
