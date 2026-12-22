"""Exact whole-hectare variant and a separate check of the saved witnesses.
The objective concerns endpoint transitions, not paired map validation.
No imports from the producer of the witnesses.
"""
from pathlib import Path
import sys,itertools,math
from fractions import Fraction as F
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import load,dump,r
root=r/'transfer'
src=load(root/'post-source.json')['J059']['tables']
def square(k):
    return [[int(s.replace(',',''))for s in row[1:6]]for row in src[str(k)][1:6]]
A=square(10);B=square(11)
D=range(5);J=(0,2,3,4)
def check(M,c):
    assert len(M)==5 and min(t for panel in M for row in panel for t in row)>=0
    assert [[sum(M[i][j])for j in D]for i in D]==A
    assert [[sum(M[i][j][k]for i in D)for k in D]for j in D]==B
    U=[[sum(M[i][j][k]for j in D)for k in D]for i in D]
    return sum(F((abs(U[1][i]-U[i][1])-c)**2,(U[i][1]+U[1][i]))for i in J), U
def fill(p,c):
    # Explicit flows on optimal face. Inflows to C use different strata for c=0 and c=1.
    if c==0:
        Z=[[3603,794,0,496],[4375,7129,0,3574],[52,107,0,3157],[0]*4,[0,0,6254,0]]
    else:
        Z=[[4622,271,0,0],[4375,7129,0,3574],[117,0,0,3199],[0]*4,[0,0,6254,0]]
    X=[[1361,0,0,0],[263,184,2463,435],[p[0][0]-2602,p[1][0]-1486,0,p[2][0]-2247],[0,0,0,901],[978,1302,0,911]]
    M=[[[0]*5 for j in D]for i in D]
    M[1][1][1]=26301
    for j in D:
        for a,i in enumerate(J):M[1][j][i]=X[j][a];M[i][j][1]=Z[j][a]
        # Residual counts need no forbidden positions. Pair in reverse row order.
        u=[i for i in reversed(J) for _ in range(A[i][j]-M[i][j][1])]
        v=[k for k in J for _ in range(B[j][k]-M[1][j][k])]
        assert len(u)==len(v)
        for i,k in zip(u,v):M[i][j][k]+=1
    value,U=check(M,c)
    assert [(U[1][i],U[i][1])for i in (0,2,4)]==[q[:2]for q in p]
    return value,M
def ranges(out):
    caps=[];need=[]
    for j in D:
        h=26301*(j==1)
        if out:
            need.append(A[1][j]-h-2463*(j==1))
            caps.append([B[j][i]for i in (0,2,4)])
        else:
            need.append(B[j][1]-h-6254*(j==4))
            caps.append([A[i][j]for i in (0,2,4)])
    low=[sum(max(0,k-sum(x)+x[i])for k,x in zip(need,caps))for i in range(3)]
    up=[sum(min(x[i],k)for k,x in zip(need,caps))for i in range(3)]
    return low,up
def solve(c,cont):
    # Check the equality case independently using the two source tables.
    assert check([[[F(x)for x in v]for v in row]for row in cont['tensor']],c)[0]==F(cont['minimum'])
    P=sum(A[1]);Q=sum(x[1]for x in B)
    assert [sum(x)for x in zip(*A)]==list(map(sum,B))
    H=[max(0,A[1][j]+B[j][1]-sum(B[j]))for j in D]
    assert H==[0,26301,0,0,0]
    L=B[1][3];U=sum(min(A[3][j],B[j][1])for j in D)
    X,Z=P-sum(H)-L,Q-sum(H)-U
    den=X+Z;num=Z-X-3*c
    t=F(num,den);s=F(U-L-c,U+L)
    assert 0<s<t<1
    lower=den*t**2+(U+L)*s**2
    assert lower==F(cont['minimum'])
    # On departure from the face e=u=v=0, at least one slack costs this much.
    price=[2*s+s*s-2*t+t*t,2*t+t*t-2*s-s*s,2*t-t*t-2*s+s*s]
    assert min(price)>0
    x0,x1=ranges(True);z0,z1=ranges(False)
    # For truncated objectives discard z-x<=1 by the linear minorant first.
    assert min(t*t*(x+z)-2*t for x,z in zip(x0,z0))>min(price)
    assert min(price)>F(6,100)
    # For any integer point outstanding, |b| <= 46, where b is the
    # numerator of z-x-c-t(x+z) over den. Larger slacks cost >=47^2/den^3.
    cutoff=47
    candidates=[]
    for i in range(3):
        a=[]
        for x in range(x0[i],x1[i]+1):
            v=den*c+x*(den+num)
            for z in range(max(z0[i],(v-cutoff)//(den-num)+1),min(z1[i],(v+cutoff-1)//(den-num))+1):
                b=(den-num)*z-v
                assert abs(b)<cutoff and z-x>1
                a.append((x,z,b))
        candidates.append(a)
    values=[]
    for p in itertools.product(*candidates):
        if sum(x for x,z,b in p)==X and sum(z for x,z,b in p)==Z:
            cost=sum(F(b*b,den*den*(x+z))for x,z,b in p)
            values.append((cost,p))
    cost,p=min(values)
    assert cost<min(min(price),F(cutoff**2,den**3))
    actual,M=fill(p,c)
    assert actual==lower+cost
    return dict(shift=c,prices=list(map(str,price)),bounds=[x0,x1,z0,z1],cutoff=cutoff,
                choices=list(map(len,candidates)),sums=len(values),continuous=str(lower),
                gap=str(cost),best=str(actual),face=p,witness=M)
def run():
    z=[solve(c,a)for c,a in enumerate(load(root/'paired.json')['couplings'])]
    assert z[0]['gap']=='0'and F(z[1]['gap'])>0
    return z
if __name__=='__main__':
    z=run();dump(root/'whole.json',z)
    for x in z:
        print({k:v for k,v in x.items()if k!='witness'},float(F(x['gap'])))
