"""Build 32 groups indexed by 3 layers. Plane indices are only a recipe.
The independent local verifier (parity.py) uses the original Pauli strings.
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import balance as b
from parity import R,source,load
# First index selects AB|CD, AC|BD or AD|BC. Within each block, two
# lexicographic permutations of [0,1,2,3] in row-major order.
base=[7,143,173,182,414,359,529,568,576,751,976,1151,1168,1343,1561,1686,
      314,370,63,67,483,466,276,261,576,760,967,1151,1485,1213,1640,1420]
def build():
    b.build(source)
    Y=sum(b.planes,[])
    recipe=[[0,7,16,23]]+[[16*j+i for i in range(16)if i not in (0,7)]for j in (0,1)]
    planes=[[base[i]for i in z]for z in recipe]
    def cells(x):
        q=b.extend(Y[x])&(b.S|b.K|b.core)
        q|=b.extend(q)&(b.Z|b.minor)
        assert b.legal(q)
        return list(b.bits(q))
    return dict(planes=planes,lists=[[cells(i)for i in v]for v in planes])
if __name__=='__main__':
    got=build()
    if (here/'input').is_dir():assert got==load(R/'layers.json')
    else:
        from common import dump
        dump(R/'layers.json',got)
    print('PASS',got['planes'])
