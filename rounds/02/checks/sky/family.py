"""Continuous metric identifiability certificate. Python >= 3.10."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from hip_verify import *
DEN=10**21  # units of degree squared
def ceildiv(n,d):return -((-n)//d)
def angular_sq_bounds(z,eps):
    # theta^2 = 2 sum_{n>=1} (2*(1-cos theta))^n / (n^2*binom(2n,n))
    # for pairs closer than 1.15 degrees. Endpoints are rigorous integers.
    assert 0<z-eps and 4000*(z+eps)<S*S
    low=hi=0
    for n in range(1,9):
        c=n*n*math.comb(2*n,n)*S**(2*n-2)
        low+=(2*DEN*180**2*(2*(z-eps))**n)//(c*PU**2)
        hi+=ceildiv(2*DEN*180**2*(2*(z+eps))**n,c*PL**2)
    # tail at most 2*(1/2000)^9/(1-1/2000) * (180/pi)^2 degrees squared
    assert 2*2000*60**2*DEN<1999*2000**9
    return low,hi+1
def linear(Y,q,t=1000):
    # Y = flat, angular lower, angular upper
    c,d,e=Y
    return ((t-q)*c+q*d,(t-q)*c+q*e)
def span(P,Q):
    # Parameter where P and Q meet, with P initially below and eventually above Q.
    x=P[0];y=Q[0]
    assert x<y and P[1]>Q[2]
    return (Fraction(y-x,y-x+P[2]-Q[1]),Fraction(y-x,y-x+P[1]-Q[2]))
def spell(v):
    k=10**17
    p=(v[0]*k)//1
    q=ceildiv(v[1]*k,1)
    return [int(p),int(q)]
def kk7(A,dec,H):
    # Any center which does not admit an outsider from 'dec' must have radius
    # strictly below the nearest chart distance to such an outsider.
    V,eps=unit({i:H[i]for i in A})
    err=3*(2*S*eps+eps**2)
    out=[]
    for j in sorted(A):
        near=min(flat_code(*H[j][:2],*H[k][:2])for k in dec-A)
        bound=math.isqrt(near)+1
        assert bound<180*D
        # Using a larger threshold and the most inclusive cosine endpoint can only
        # overcount. No exact comparison with the nearest distance is needed.
        cap=(S-trig(bound,False)[0])*S+err
        if sphere_code(V[j],V[23279])<=cap:
            num=sum(sphere_code(V[j],V[i])<=cap for i in A)
            out.append([j,num,bound])
    assert [i for i,n,w in out]==[23279,23287,23295,23328,23473,23508]
    assert max(n for j,n,w in out)<=6
    return out

def verify_family(data):
    H=raw(data/'nasa-main.tdat.gz')
    Y=catalogue(data);A=set(sum(Y,[]))
    dec,I,J=inputs(H)
    flat,small,grid,buckets,mid,proof=angles(H)
    err=proof['dot_error']
    assert {34371}==A-dec
    lo=dec|{34371};hi=J-{17489,37653}
    assert lo<=I<=hi
    results={'k7':kk7(A,dec,H)}
    # k <= 5: k=1 clearly returns the whole input. For k>=2 a 0.6-degree
    # radius already admits an outsider at k=5 in the flat metric. Below this,
    # even at k=2 and true sky distances HIP 26697 cannot be reached within A.
    assert len(set(sum(classification(dec,flat,(6*D//10)**2,5)['groups'],[]))-A)>0
    assert 26697 in A and 26697 not in sum(classification(A,small,mid[0],2)['groups'],[])
    # Squared distances in both metrics, each compared edge-wise via endpoint bounds.
    F={(i,j):(flat_code(*H[i][:2],*H[j][:2])*(DEN//D**2),*angular_sq_bounds(z,err))for z,i,j in small}
    assert DEN%D**2==0
    keys=[(34680,34818),(33673,33814),(52502,52736)]
    L,U,V=[F[k]for k in keys]
    results.update(scale=DEN,lines=[list(t)for t in [L,U,V]])
    assert L[1]*16>9*DEN and max(x[0]for x in [L,U,V])<DEN
    assert U[0]>L[0] and linear(U,40)[0]>linear(L,40)[1]
    # For any competitor and threshold affine in t, extremal differences occur
    # at the two ends. 'maybe' includes every possibly strictly shorter edge.
    def edges(key,end):
        out=[];inside=[]
        for e,g in F.items():
            if e==key:
                inside.append((0,*e));continue
            c,d=linear(g,end);a,b=linear(F[key],end)
            if g[0]<F[key][0] or c<b:out.append((0,*e))
            if g[0]<=F[key][0] and d<=a:inside.append((0,*e))
        return out,inside
    def reach(G,X):
        return set(sum(classification(X,G,0,6)['groups'],[]))
    # Necessary lower radius, even if all the centers could be chosen in A.
    possible,_=edges(keys[0],1000)
    assert 34999 in A and 34999 not in reach(possible,A)
    # At t>=.04 V is below L(1). Distances decrease with t.
    assert linear(V,40)[1]<1000*L[1]
    for q,i in [(1,33673),(2,52370)]:
        _,need=edges(keys[q],40)
        assert i not in A and i in reach(need,lo)
    # Thus all admissible parameters have t<.04 and g_L <= r^2 < min(g_U,g_V).
    for i in [17489,37653]:
        assert i in sum(classification(lo|{i},flat,(75*D//100)**2,6)['groups'],[])
    # Conversely sandwich every admissible graph by fixed edge sets on
    # the smallest and largest permissible inputs.
    _,inside=edges(keys[0],40)
    y,_=edges(keys[1],40);z,_=edges(keys[2],40)
    outer=sorted(set(y)&set(z))
    assert set(inside)<=set(outer)
    lower=classification(lo,inside,0,6);upper=classification(hi,outer,0,6)
    assert lower==upper and lower['groups']==Y
    assert all(v==sorted(v)for v in lower['groups'])
    results.update(sandwich=[len(inside),len(outer),lower['ncore'],lower['nsets'],lower['n']])
    # Enclose the switch U=V, the cutoff at fixed radius 0.8, and L=V.
    turns=[span(U,V),span((64*DEN//100,)*3,V),span(L,V)]
    assert 0<turns[0][0]<=turns[0][1]<turns[1][0]<=turns[1][1]<turns[2][0]<=turns[2][1]<Fraction(1,25)
    assert U[0]*100>64*DEN>L[0]*100
    results.update(at_scale_1e17=[spell(record)for record in turns],
                   fixed_choices=math.comb(46,16))
    # Post-hoc deletion audit. These ten stars form the S42 component.
    B=set(load(data/'sky-results.json')['groups']['S']['groups'][41])
    assert len(B)==10 and B<=dec-A
    assert results['k7']==kk7(A,dec-B,H)
    assert set(sum(classification(dec-B,flat,(6*D//10)**2,5)['groups'],[]))-A
    # Necessary events survive every removal except possibly of the six
    # neighbors of 52502. U remains compulsory on the whole segment [0,1].
    _,u_min=edges(keys[1],1000)
    assert 33673 in reach(u_min,lo-B)
    _,v_min=edges(keys[2],40)
    witness=sorted(({52502}|{j if i==52502 else i for _,i,j in v_min if 52502 in (i,j)})&B)
    assert len(witness)==6 and 52370 in witness
    assert 52370 in reach(v_min,set(witness))
    for i in [17489,37653]:
        assert i in sum(classification((lo-B)|{i},flat,(75*D//100)**2,6)['groups'],[])
    assert classification(lo-B,inside,0,6)==lower
    # If one of these six is removed, every other ambiguity may be varied.
    t2=span(L,U);tf=span((64*DEN//100,)*3,U)
    assert 0<tf[0]<tf[1]<t2[0]<t2[1]<Fraction(6,100)
    _,inside2=edges(keys[0],60)
    outer2,_=edges(keys[1],60)
    c=classification(lo-B,inside2,0,6)
    assert c==lower and set(inside2)<=set(outer2)
    top=[]
    for i in witness:
        f=classification(hi-{i},outer2,0,6)
        assert c['groups']==f['groups'] and c['ties']==f['ties']
        assert all(set(u)<=set(v) for u,v in zip(c['core'],f['core']))
        extras=set(sum(f['core'],[]))-set(sum(c['core'],[]))
        assert extras=={42459,42715} and extras<=set(c['groups'][30])
        # These two are already attached to old core 31 at the lower extreme.
        # Any new core therefore joins that same component. No possible reordering.
        assert min(extras)>min(c['core'][29]) and min(c['core'][30])<min(c['core'][31])
        top.append([i,f['ncore']])
    results['removals']=dict(stars=sorted(B),witness=witness,higher=top,
                             at_scale_1e17=[spell(tf),spell(t2)])
    return results
if __name__=='__main__':
    if not __debug__:raise SystemExit('Run without -O')
    d=Path(sys.argv[1]) if len(sys.argv)>1 else here/'data'
    got=verify_family(d)
    assert got==load(d/'family.json')
    print('PASS continuous metric family',got['at_scale_1e17'],got['sandwich'])
