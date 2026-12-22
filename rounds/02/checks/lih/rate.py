"""Integer certificate that the restricted 49-option rate equals 49/3."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from verify import *
from fractions import Fraction as F
witness=[26,41,55,139,140,159,170,215,216,223,231,239,246,256,263,273,277,282,335,
         337,344,347,371,379,386,399,402,414,416,421,424,427,452,457,472,519,523,
         530,541,555,559,562,571,579,581,582,595,606,629]
def run():
    U,B,F0,hi,n=local()
    cells=sum(F0,[])+[U]
    D=mask(witness)
    assert D.bit_count()==len(cells)==49
    assert all((g&D).bit_count()==3 for g in cells)
    hits=Counter(tuple(i for i,v in enumerate(cells)if v>>j&1)for j in range(630))
    assert len(hits)==280 and all(len(t)==3 for t in hits)
    v=289;result=[17,289]
    for j in range(3,8):
        v=(v*49+2)//3;result.append(v)
    import math
    q=F(49,48)
    assert q**33<2<q**34
    # Without rounding one can still exploit L_2 = 289.
    crossover=next(n for n in range(2,36)if 289*49**(n-2)>(2*16**n-14**n)*3**(n-2))
    return dict(witness=witness,rows=len(hits),Llower=result,crossover=crossover)
if __name__=='__main__':
    x=run()
    if (here/'input').is_dir():assert x==load(R/'rate.json')
    else:dump(R/'rate.json',x)
    print('PASS',x)
