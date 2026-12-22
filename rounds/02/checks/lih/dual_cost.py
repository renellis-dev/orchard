"""Cross-check the positive expansion and random-subspace bound for all labelled
simple graphs through order five. The proof for all n is in the note 01p.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from parity import *
def lower(n,w,v):
    # alpha = w / (w+2v). 0 and all-space choices have weights 2w and w;
    # preferred line weight 2v-2w. All denominators are w+2v.
    assert 0<w<=v
    return sum(math.prod([2*w,2*v-2*w,w][k]for k in z)*2**max(0,sum(z)-n)
               for z in product(range(3),repeat=n))
def verify(n,w,v):
    Q=(w+2*v)
    low=lower(n,w,v)
    total=0;best=None
    edges=list(combinations(range(n),2))
    count=1<<len(edges)
    for g in range(count):
        E=[e for j,e in enumerate(edges)if g>>j&1]
        actual=sum(w**a.count(0)*v**(n-a.count(0))for a in family(n,E))
        adj=[sum(1<<(i^j^k)for i,j in E if k==i or k==j)for k in range(n)]
        dual=sum(w**a.bit_count()*math.prod((2*v-w)if (t&a).bit_count()%2 else Q
                        for j,t in enumerate(adj)if not a>>j&1) for a in range(1<<n))
        assert actual*2**n==dual>=low
        best=min(best,actual)if best is not None else actual
        total+=actual
    assert total*2**n==count*(2*Q**n-(2*v)**n)
    return dict(n=n,w=w,v=v,graphs=count,scaled_lower=str(F(low,Q**n)),
                minimum=best,mean=str(F(total,count)))
def run():
    return [verify(n,w,v)for n in range(1,6)for w,v in ((1,1),(4,14))]
if __name__=='__main__':
    report=run()
    if (here/'input').is_dir():assert load(R/'dual-cost.json')==report
    else:dump(R/'dual-cost.json',report)
    print('PASS',sum(t['graphs']for t in report),'graph/price pairs')
