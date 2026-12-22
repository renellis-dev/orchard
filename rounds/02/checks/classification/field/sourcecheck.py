"""Read the exact numeric cells from JATS, without using the ranking parser."""
from pathlib import Path
import sys
from xml.etree import ElementTree as ET
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import m,r,load,sha,dump
from paired import T4,T5,T6,A,B2,Q
def extract(p):
    return [''.join(x.itertext()).strip().replace('\xa0',' ')for x in p]
def get():
    out={}
    for i,which in [(59,[4,5,6,8,10,11]),(100,[2]),(182,[3])]:
        key=f'J{i:03d}';name=key+'.xml'
        p=m/'transfer'/name
        if not p.exists():p=p.parent/'retry'/name
        meta=next(row for row in load(r/'transfer/pool.json')if row['id']==key)
        tree=ET.parse(p)
        assert tree.findtext('.//article-id[@pub-id-type="doi"]')==meta['doi']
        tables={}
        for j in which:
            e=tree.findall('.//table-wrap')[j-1]
            assert e.findtext('label').strip().rstrip('.')==f'Table {j}'
            rows=[extract(t)for t in e.findall('.//tr')]
            # Restrict to values used in the study, excluding prose/title/footnotes.
            if i==59:
                if j in (4,5,6,10,11):
                    v=2 if j<=6 else 1
                    a=[[int(z.replace(',',''))for z in rr[1:6]]for rr in rows[v:v+5]]
                    assert a=={4:T4,5:T5,6:T6,10:A,11:B2}[j]
                else:assert [x[1].replace(',','')for x in rows[1:8]]==Q
                if j in (4,5,6):
                    leg=' '.join(e.find('table-wrap-foot').itertext())
                    assert all(t in leg for t in {4:['91.36','0.865'],5:['90%','0.875'],6:['89.02','0.85']}[j])
            tables[str(j)]=rows
        out[key]=dict(doi=meta['doi'],pmc=meta['pmc'],xml_sha256=sha(p),tables=tables)
    return out
if __name__=='__main__':
    x=get();dump(r/'transfer/post-source.json',x)
    print(*(v['xml_sha256']for v in x.values()))
