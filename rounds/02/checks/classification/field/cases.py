"""Post-freeze audits. All numerical statements are conditional on the source
pairing, ordinary unweighted Cohen kappa and the models indicated in the report.
Run only on the small input files supplied. No network, no external packages.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from concentration import *
from bounds import box, kappa_bounds, possible_counts
from history import dm,vec
from common import r,load,dump
from itertools import permutations
from math import sqrt

def col(x):return list(map(sum,zip(*x)))
def row(x):return list(map(sum,x))
def ok(val,token):
    l,h=cell(token)
    return l<=val<=h

def audit(m):
    p,q=cell(m['oa']);k,l=cell(m['k'])
    K=len(m['x'])if 'x'in m else 5
    assert 0<p<=q<1 and 0<k<=l<1
    a=dict(oa=m['oa'],k=m['k'],K=K,real=box(K,p,q,k,l),cap=kappa_bounds(K,q)[1],
            exceeds_oa=k>q,required_min=required(p,l),required_max=required(q,k))
    if 'x'in m:
        mat=m['x'];n,d,s,P,H=calc(mat)
        a.update(n=n,d=d,s=s,P=P,H=H,P_ok=ok(P,m['oa']),H_ok=ok(H,m['k']),
                reported_row_ok=row(mat)==m['row'],reported_col_ok=col(mat)==m['col'],
                counts=list(range(ceil(p*n),floor(q*n)+1)),
                intervals=list(possible_counts(K,n,p,q,k,l)))
    return a

def swapped(m):
    x=m['x'];n,d,s,P,H=calc(x)
    assert n==45 and row(x)==[15]*3 and s*3==n*n
    possible=[z for z in range(n+1)if ok(F(z,n),m['k']) and ok((3*F(z,n)-1)/2,m['oa'])]
    assert possible==[d] and ok(P,m['k']) and ok(H,m['oa'])
    return possible

def tight(m):
    a=col(m['x']);n=sum(a)
    p,q=cell(m['oa']);k,l=cell(m['k'])
    result=threshold(a,p,l)
    # Relaxation: take half a percentage point about OA and keep printed k precision
    more=threshold(a,(p+q)/2-F(1,200),l)
    for tst in [result,more]:
        if 'witness'in tst:
            assert ok(calc(tst['witness'])[4],m['k'])
    result['coarse_bracket']=more['bracket']
    result['coarse_mean_lower']=more['mean_lower']
    return result

def discrete_witness(m):
    a=sorted(col(m['x']),reverse=True)
    n=sum(a)
    assert a==[1084,1005,470,429,135,125,90] and n==3338
    (d,lo,hi),=possible_counts(7,n,*cell(m['oa']),*cell(m['k']))
    e=n-d
    assert (d,lo,hi)==(2072,3670544,3670556)
    assert cap(a,52,e)<lo<=cap(a,53,e)
    x=extremal(a,53,e)
    assert calc(x)[:3]==(3338,2072,3671886)
    x[3][0]-=2;x[3][2]+=2
    N,D,S,P,H=calc(x)
    assert (N,D)==(n,d) and tv(a,row(x))==53 and lo<=S<=hi
    assert ok(P,m['oa']) and ok(H,m['k'])
    return dict(t=53,ref_old=a,ref_new=row(x),pred=col(x),x=x,s=S,p=P,k=H,
                cap52=cap(a,52,e),cap53=cap(a,53,e),lo=lo,hi=hi)

def two_maps(m):
    a=sorted(col(m['x']),reverse=True)
    n=sum(a)
    x=send(a,[0]*6)
    y=send(a,[479,468,388,0,0,0])
    M,T=calc(x),calc(y)
    assert row(x)==row(y)==a
    p=(M[3]+T[3])/2;k=(M[4]+T[4])/2
    assert ok(p,m['oa']) and ok(k,m['k'])
    assert ceil(cell(m['oa'])[0]*n)>floor(cell(m['oa'])[1]*n)
    return dict(matrices=[x,y],stats=[M,T],p=p,k=k)

def compare(a,b):
    x=a['x'];y=b['x']
    assert col(x)==col(y)
    n=sum(col(x))
    agreements=sum(min(i,j)for ra,rb in zip(x,y)for i,j in zip(ra,rb))
    fewest=sum(max([0]+[u+v-sum(ra)for u,v in zip(ra,rb)])
              for ra,rb in zip(zip(*x),zip(*y)))
    # Binary correctness discordance, stratified by reference.
    pa=col(x)
    D=[(rx[i],ry[i])for i,(rx,ry)in enumerate(zip(x,y))]
    mis_min=sum(abs(t-z)for t,z in D)
    mis_max=sum(min(t+z,2*h-t-z)for (t,z),h in zip(D,pa))
    corr=lambda t:vec([list(z)for z in zip(*t)])
    va,vb=corr(x),corr(y)
    d=dm(va,vb,True)
    # Verify both extremal witnesses by explicit expansion of the centered differences.
    for ix,records in enumerate(d['witness']):
        XX=[[0]*len(pa)for _ in pa];YY=[[0]*len(pa)for _ in pa]
        v=0
        for i,j,u,c in records:
            XX[i][j]+=c;YY[i][u]+=c
            v+=c*(F(va['U'][i][j],va['q']**2)-F(vb['U'][i][u],vb['q']**2))**2
        assert XX==va['X'] and YY==vb['X']
        assert (va['k']-vb['k'])**2==v*d[['low','high'][ix]]
    return dict(unequal_predictions=[n-agreements,n-fewest],unequal_correctness=[mis_min,mis_max],
              p_difference=F(sum(t-z for t,z in D),n),k_difference=va['k']-vb['k'],
              abs_Z=[sqrt(d['low']),sqrt(d['high'])],abs_cond=[sqrt(t)for t in d['cond']],dm=d)

def relabel(m):
    x=m['x'];I=range(len(x));n=sum(row(x))
    fixed=max(sum(x[i][j]for i,j in enumerate(p))for p in permutations(I))
    best=sum(max(t)for t in x)
    assert best==fixed
    return [best,F(best,n)]

def run(C):
    T={j:C['L396.%s'%j]for j in range(6,10)}
    A={k:audit(m)for k,m in C.items()}
    for j in range(6,10):A['L396.%s'%j]['relabel']=relabel(T[j])
    for k,m in C.items():
        if k.startswith('L311'):A[k]['swap']=swapped(m)
    assert sum(1 for k,v in A.items()if k.startswith('L311') and v['exceeds_oa'])==4
    assert all(v['cap']<cell(v['k'])[0] for k,v in A.items()if k.startswith('L260'))
    assert ok(A['L331']['P'],'87.83%') and A['L331']['H_ok']
    assert ok(A['L396.6']['H'],T[7]['k'])
    assert all(i!=j for i,j in zip(T[7]['col'],col(T[7]['x'])))
    assert required(cell(T[7]['oa'])[0],cell(T[7]['k'])[1])>F(max(T[7]['col']),sum(T[7]['col']))
    t=T[8]['x'][:];t[1],t[6]=t[6],t[1]
    assert t==T[9]['x']
    return dict(audit=A,concentration={'L396.%s'%j:tight(T[j])for j in [7,8,9]},
                witness53=discrete_witness(T[8]),two_maps=two_maps(T[9]),
                paired=dict(Sentinel=compare(T[6],T[7]),Landsat=compare(T[8],T[9])))

if __name__=='__main__':
    base=r/'field'
    D=run(load(base/'examples.json'))
    dump(base/'example_results.json',asjson(D))
    R=approx(D)
    for i,a in R['audit'].items():
        print(i,a['real'],round(a['cap'],6),a['exceeds_oa'],a.get('counts',''),a.get('P',''),a.get('H',''))
    for k,a in R['concentration'].items():
        print(k,*[a[s]for s in ('cap_at_zero','need','mean_lower','bracket','coarse_bracket','coarse_mean_lower')])
    print(R['witness53'])
    print({k:v for k,v in R['two_maps'].items()if k!='matrices'})
    for k,v in R['paired'].items():print(k,{j:s for j,s in v.items()if j!='dm'})
