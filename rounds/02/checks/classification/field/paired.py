"""Standalone, all integers/rationals. Sources: article 10.1155/tswj/9988886.
Only the first matrix was used in the held-out test. Everything else in this
file concerns a follow-up investigation. Rows/columns follow printed labels.
"""
from pathlib import Path
import sys,math,itertools
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import load,r,dump
from bounds import F,calc,cell
from concentration import asjson,required,cap,tv,extremal
from mean import hull
B=r/'transfer'
# Printed validation matrices. Row "classified", column "reference".
T4=[[45,4,0,0,0],[1,48,0,0,1],[1,0,43,3,3],[1,0,0,43,0],[0,0,3,4,43]]
T5=[[47,1,0,1,1],[0,46,2,2,0],[0,1,46,3,0],[0,1,2,46,1],[3,0,4,3,40]]
T6=[[45,1,0,2,1],[0,43,0,4,3],[1,1,46,1,1],[0,4,0,43,0],[1,3,1,3,42]]
Q=['847.32','1024.56','692.18','534.91','218.74','187.63','156.42']
# Rows 1988, columns 2003, then rows 2003, columns 2018.
# Both tables in hectares, never treat hectares automatically as samples.
A=[[5144,4375,631,455,994],[1361,29646,1611,901,3191],[794,7129,1242,1539,2831],
   [0,0,0,3803,8434],[496,3574,4829,10001,12713]]
B2=[[1680,4893,327,580,315],[263,41379,184,2463,435],[591,3316,2292,979,1135],
    [0,0,0,14420,2279],[978,6254,1302,2300,17329]]
idx=range(5);D=[0,2,3,4];C=1
def rows(a):return list(map(sum,a))
def cols(a):return list(map(sum,zip(*a)))
def label(A,oa,k):
    n,d,s,p,q=calc(A)
    l,h=cell(oa);u,v=cell(k)
    assert l<=p<=h
    c=cols(A);r1=rows(A)
    possible=[i for i in range(n+1)if l*n<=i<=h*n]
    need=required(l,v)
    def row(x):
        gap=next((t for t in range(n)if cap(x,t,n-d)>=required(p,v)*n*n),None)
        ans=dict(marginal=x,mean_min=hull(x,l)[0],chance_cap=F(max(x),n),floor=gap)
        if gap:
            W=extremal(x,gap,n-d)
            assert calc(W)[3]==p and calc(W)[4]<=v
            ans.update(witness=W,witness_k=calc(W)[4],touches_interval=u<=calc(W)[4])
        return ans
    return dict(oa=oa,k=k,n=n,d=d,s=s,p=p,kappa=q,compatible=u<=q<=v,diagonals=possible,chance_needed=need,
                reference=row(c),classified=row(r1))
def first(q,c):
    # For a given m=b+c and continuity adjustment c0 in {0,1}, the
    # expression is (|b-c|-c0)^2/m. Check the rounding interval exactly.
    l,h=cell(q)
    for m in range(1,20000):
        lo=math.isqrt(math.floor(l*m))
        hi=math.isqrt(math.floor(h*m))
        for k in range(lo,hi+1):
            v=k+c
            if v>m or (v+m)%2 or not l*m<=k*k<=h*m:continue
            a,b=(m+v)//2,(m-v)//2
            assert (abs(a-b)-c)**2==k*k
            return dict(discordance=m,b=a,c=b,value=F(k*k,m))
    raise AssertionError
def bridge(Cidx=1):
    assert cols(A)==rows(B2)
    t=Cidx
    p=rows(A)[t];q=cols(B2)[t]
    H=[max(0,A[t][j]+B2[j][t]-sum(B2[j]))for j in idx]
    remaining=[min(A[t][j],B2[j][t])for j in idx]
    return p,q,H,remaining
def coupling(c):
    # Optimize the sum over C vs four other classes, for c=0/1.
    # Lower bound by support planes to z^2 / m. Sharp witness in hectares.
    p,q,H,_=bridge(C)
    X,Z=p-sum(H),q-sum(H)
    assert H==[0,26301,0,0,0] and (X,Z)==(10409,29541)
    # Index 3 is the settlement class. x = C -> i, z = i -> C.
    # Starting at the minimum C-C overlap, the middle C stratum forces
    # x_settlement >= 2463. The reverse has capacity 6254 in all strata.
    L=B2[1][3];U=sum(min(A[3][j],B2[j][1])for j in idx)
    assert (L,U)==(2463,6254)
    s=F(U-L-c,U+L);t=F((Z-U)-(X-L)-3*c,(Z-U)+(X-L))
    dx=lambda v:-2*v-v*v
    dz=lambda v:2*v-v*v
    # Increasing an overlap by d costs at least -(dx(s)+dz(t))d.
    assert 0<s<t<1 and dx(t)<dx(s)<0<dz(s)<dz(t) and dx(s)+dz(t)<0
    value=dx(s)*L+dz(s)*U+dx(t)*(X-L)+dz(t)*(Z-U)-2*c*(s+3*t)
    assert value==s*s*(L+U)+t*t*(Z+X-L-U)
    # Choose a feasible optimum as aggregate inflows/outflows by intermediate j.
    # x and z share the C-C amount, but otherwise can be chosen independently.
    JJ=[[3603,794,0,496],[4375,7129,0,3574],[0,0,0,3316],[0]*4,[0,0,6254,0]]
    II=[[1361,0,0,0],[263,184,2463,435],[0]*4,[0,0,0,901],[978,1302,0,911]]
    for i in (0,1,3):
        II[2][i]=(cols(JJ)[i]*(1-t)-c)/(1+t)-cols(II)[i]
    # Fill the residual 4x4 table by the NW corner rule for each stratum.
    M=[[[F(0)for k in idx] for j in idx]for i in idx]
    for j in idx:
        M[C][j][C]=H[j]
        for i,x,z in zip(D,II[j],JJ[j]):
            M[C][j][i]=x;M[i][j][C]=z
        rv=[A[i][j]-M[i][j][C]for i in D]
        cv=[B2[j][k]-M[C][j][k]for k in D]
        assert sum(rv)==sum(cv) and min(rv+cv)>=0
        for h,i in enumerate(D):
            for l,k in enumerate(D):
                v=min(rv[h],cv[l]);M[i][j][k]=v;rv[h]-=v;cv[l]-=v
    assert min(z for a in M for b in a for z in b)>=0
    assert [[sum(M[i][j])for j in idx]for i in idx]==A
    assert [[sum(M[i][j][k]for i in idx)for k in idx]for j in idx]==B2
    K=[[sum(M[i][j][k]for j in idx)for k in idx]for i in idx]
    hit=sum(F((K[i][C]-K[C][i]-c)**2,K[i][C]+K[C][i])for i in D)
    assert hit==value
    return dict(shift=c,slopes=[s,t],minimum=value,tensor=M,endpoint=K)

def common_area():
    # If one case is s hectares, c=0 or 1, the sum of the four chi terms
    # is at least (19127 - 4*s)^2/(39962*s) for small s.
    s0=F(59,20);upper=sum(cell(z)[1]for z in Q[:4])
    assert 19127-4*s0>0 and (19127-4*s0)**2>upper*39962*s0
    vals=[B2[1][2],B2[1][0],B2[0][4],B2[0][3]]
    assert vals==[184,263,315,580]
    def possible(v):
        work=[(s0,F(2000),[])]
        history=[]
        for x in v:
            nextset=[]
            for l,h,q in work:
                for k in range(1,1+math.floor(F(2*x+1,2)/s0)):
                    a,b=max(l,F(2*x-1,2*k)),min(h,F(2*x+1,2*k))
                    if a<=b:nextset.append((a,b,q+[k]))
            work=nextset;history.append(len(work))
        return work,history
    work,h=possible(vals)
    assert not work
    # All proper subsets admit at least one numerical scale s>=s0 when
    # considered in isolation. This does not reconstruct the entire map.
    control=[possible(vals[:i]+vals[i+1:])[0][0]for i in range(len(vals))]
    return dict(s=s0,at_bound=(19127-4*s0)**2/(39962*s0),entries=vals,stages=h,controls=control)
def run():
    assert next(x for x in load(B/'matrix.json')if x['id']=='J059')['matrix']==T4
    test=[label(T4,'91.36%','0.865'),label(T5,'90%','0.875'),label(T6,'89.02%','0.85')]
    errors=sum(x['n']-x['d'] for x in test)
    assert errors==73
    assert min(cell(s)[0]for s in Q)>errors
    square=[[first(s,c)for s in Q]for c in range(2)]
    low=sum(cell(x)[0]for x in Q[:4]);high=sum(cell(x)[1]for x in Q[:4])
    p,q,H,up=bridge()
    turn=p+q-2*sum(H)
    delta=q-p
    unlinked=F((delta-4)**2,p+q)
    linked=F((delta-4)**2,turn)
    # Robust to +-1/2 ha in each printed cell, allowing margins to move.
    # At most 2.5 ha per endpoint, and the middle stratum term at most 3.5 ha.
    soft=F((delta-5-4)**2,turn+5+7)
    assert linked>unlinked>high and soft>high
    return asjson(dict(scale=common_area(),validation=test,errors=errors,counts=square,endpoints=[p,q],
                        sum_chi=[low,high],H=H,Hmax=up,max_turn=turn,
                        marginal_lower=unlinked,linked_lower=linked,robust=soft,
                        couplings=[coupling(c)for c in (0,1)]))
if __name__=='__main__':
    out=run()
    dump(B/'paired.json',out)
    for u in out['validation']:
        print(u['n'],u['d'],float(F(u['kappa'])),u['compatible'],u['diagonals'])
        for name in ('reference','classified'):
            v=u[name]
            print(name,v['floor'],v.get('touches_interval'),float(F(v['mean_min'])),float(F(v.get('witness_k',0))))
    for q in ('sum_chi','max_turn','marginal_lower','linked_lower','robust'):
        x=out[q];print(q,x,float(F(x))if not isinstance(x,list)else '')
    for z in out['couplings']:print(z['minimum'],float(F(z['minimum'])))
