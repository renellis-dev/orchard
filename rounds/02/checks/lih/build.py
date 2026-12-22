"""Rebuild the three families from the old deletion witness. Standard library."""
from pathlib import Path
from itertools import product
import json,sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import balance as b
if (here/'input').is_dir():
    source=here.parents[3]/'cases/lih/lih_jw.json';old=here/'input/upper16.json'
else:
    import sys
    sys.path.insert(0,str(here.parent))
    from common import M,r
    source=M/'quantum/zenodo-23202274/lih_jw.json'
    old=r/'lih/upper16.json'

id4=(0,1,2,3)
choice=[(id4,id4),((0,1,3,2),(0,3,2,1)),((0,2,3,1),(0,3,1,2))]

def build():
    b.build(source)
    ref=b.load(old)['groups']
    rows=[b.bitset(b.words.index(z)for z in u)for u in ref]
    missed=b.mask&~b.reduce(b.or_,rows)
    T=b.extend(missed)&b.K
    assert T.bit_count()==24 and b.legal(T) and missed.bit_count()==16
    base=[g | (b.extend(g)&T) for g in rows]
    def change(z,pair):
        d={4*t+j:4*b.ordinary[pair[j%2][b.ordinary.index(t)]]+j for j in range(4)for t in b.ordinary}
        return b.bitset(b.inv[tuple(sorted(d.get(k,k)for k in b.labels[i]))]for i in b.bits(z))
    def lst(z):return list(b.bits(z))
    families=[[lst(change(p,t))for p in base]for t in choice]
    return dict(numbering='0-based lexicographic Pauli strings',families=families,extra=lst(T),
                blocks=[lst(change(T^missed,t)) for t in choice],
                high=[0,1,2])

if __name__=='__main__':
    out=build()
    if (here/'input').is_dir():
        assert out==b.load(here/'input/families.json')
    else:
        from common import dump
        dump(r/'lih/powers/families.json',out)
    print('PASS family construction. Labels and bit groups checked separately.')
