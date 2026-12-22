from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Additional cross-checks from the same printed numerical arrays. No GIS software."""
from eco_matrix import *
from itertools import permutations,product as cart
def A(k):return [list(map(F,row))for row in X[k]['A']]
def get(k,s):return list(map(F,X[k][s]))
def matches(h,ts):return [i+1 for i,(a,b)in enumerate(zip(h,ts,strict=True)) if abs(a-F(b))>wid(b)]
def column(x):return trans([normalize(v)for v in trans(x)])
def flat(n):return list(itertools.chain(*n))
def ncm(x):return [sum(row)/len(row)for row in column(x)]
def main():
 out={};checked=load(pdir/'check-matrix.json')['stats']
 # P04: normalization and the vector fit. AW is secondary, not required to select.
 d=X['P04'];M=A('P04');w0=ncm(M)
 assert not matches(flat(column(M)),flat(d['normal'])) and not matches(w0,d['weights'])
 assert matches([dot(row,w0)for row in M],d['aw'])==[2]
 out['P04']=dict(aw=list(map(str,[dot(row,w0)for row in M])))
 # P06: cosine maximization method, sum the L2-normalized columns and normalize the resulting vector.
 d=X['P06'];M=A('P06');C=[]
 for col in trans(M):
  norm=z(dot(col,col)).root()
  C.append([v/norm for v in col])
 w0=normalize([sum(row)for row in trans(C)])
 assert all(accepts(v,t)for v,t in zip(w0,d['weights']))
 lo,hi=checked['P06']['literal']['rho']
 assert accepts(box(lo,hi),d['lam'])
 z0=checked['P06']['latent']
 assert z0['rho'][0]>z('3.00145').hi
 out['P06']=dict(cosine=rvec(w0),interval=certified(w0))
 # P10 literal matrix, not known to be the calculation input.
 assert len(checked['P10']['bad'])==36 and checked['P10']['literal']['rho'][1]<B*6
 # P11: percent weights versus equation weights. Only factor elevation differs.
 d=X['P11'];per=[int(F(t)*10)for t in d['weights']];dec=[int(F(t)*1000)for t in d['w2']]
 assert [x-y for x,y in zip(dec,per)]==[0,0,0,0,0,0,72,0]and sum(per)==1000 and sum(dec)==1072
 # Exact worst signed separation after normalizing both displayed columns.
 # abstract rank profiles from Table 6, not recorded locations. Reduce via a 1D score-difference DP.
 limits=[(1,5)]*5+[(2,4),(1,5),(2,5)]
 q={(0,0):()}
 for v,t,(lo,hi) in zip(per,dec,limits):
  q={(x+v*m,y+t*m):path+(m,) for (x,y),path in q.items()for m in range(lo-hi,hi-lo+1)}
 val,(p1,p2),path=max((min(F(x,1000),F(-y,1072)),(x,y),path) for (x,y),path in q.items()if x>0 and y<0)
 samples=[[lo+max(0,m*f) for m,(lo,hi)in zip(path,limits)]for f in (1,-1)]
 assert [dot(per,path),dot(dec,path)]==[p1,p2]
 assert all(lo<=t<=hi for v in samples for t,(lo,hi)in zip(v,limits))
 out['P11']=dict(opt=str(val),difference=[p1,p2],profiles=samples,distinct=len(q))
 # P13: 8:7:...:1 explains input under printed rounding. Does not explain fourth weight.
 m0=[[F(8-i,8-j)for j in range(8)]for i in range(8)]
 assert not matches(flat(m0),flat(X['P13']['A']))and matches(ncm(m0),X['P13']['weights'])==[4]
 # P14: check the stated root then re-normalization, then column-weighted sum.
 k='P14';d=X[k];M=A(k)
 actual=[z(prod(v)).root(10)for v in M]
 assert all(accepts(q,h)for q,h in zip(actual,d['geomean']))
 g=get(k,'geomean');v=get(k,'weights');tot=sum(g)
 assert matches(normalize(g),d['weights'])==[2] and F(d['lam'])==dot(v,list(map(sum,trans(M))))
 assert abs(F('2.98')/tot-v[1])<F('0.00005')
 assert not checked[k]['literal']['sum_possible']
 out[k]=dict(total=str(tot),w2=str(g[1]/tot),sumW=str(sum(v)),lambda_print=str(dot(v,list(map(sum,trans(M)))),),
             lambda_recompute=str(dot(normalize(g),list(map(sum,trans(M))))))
 # P15 is checked separately. Give the explicit interval separating P16.
 d=X['P16'];bad,M0=rectified(d);w1,Z=average(M0)
 assert Z[7][3].lo>z('.015').hi and d['normal'][7][3]=='0.01'
 out['P16']=dict(cell84=Z[7][3].cert(),literal83=str(column(A('P16'))[7][2]))
 assert not matches(flat(column(A('P18'))),flat(X['P18']['normal']))

 # P19. On the 1..9 reciprocal grid, a unique three-cell repair (A and normalized N only).
 d=X['P19'];M=A('P19');R=[list(map(F,q))for q in d['normal']]
 assert sum(R[i][0]for i in range(4))+F(4,20000)<1
 w0=get('P19','weights')
 assert [i for i in range(1,100)if not matches([sum(v)/i for v in R],d['weights'])]==[11]
 assert not checked['P19']['literal']['sum_possible']
 assert all(R[j][i]-R[i][i]>F(1,10000)or R[i][i]-R[j][i]>F(1,10000)for i,j in [(2,3),(3,2)])
 # Any offending A34 or A43 that is left at 1 forces at least two changes in
 # the affected normalized column since its sum must still be one.
 for col0 in [2,3]:
  vv=[v[col0]for v in R]
  assert abs(vv[2]-vv[3])>abs(1-sum(vv))+F(4,20000)
 alt=[]
 for q in [F(1,i)for i in range(9,1,-1)]+list(map(F,range(1,10))):
  Z=[v[:]for v in M]
  for i in range(4):
   for j in range(i):Z[i][j]=1/Z[j][i]
  Z[2][3],Z[3][2]=q,1/q
  err=matches(flat(Z),flat(d['A']));err2=matches(flat(column(Z)),flat(d['normal']))
  if len(err)+len(err2)<=3:alt.append((str(q),err,err2))
 assert alt==[('3',[12,15],[1])]
 out['P19']=dict(repairs=alt,N11=str(1/(1+F(1,3)+F(1,3)+F(1,5))),printed_weight_sum=str(sum(w0)),
                 source_sums=[str(sum(row)/11)for row in R])
 assert checked['P20']['literal']['compare']['EV']['inside']==6
 # P21. Verify the two last columns of the second block using unrounded values.
 d=X['P21'];M=A('P21');c=column(M);w0=ncm(M)
 assert not matches(flat(c),flat(d['normal']))and not matches([100*u for u in w0],d['weights'])
 products=[[x*y for x,y in zip(row,w0)]for row in M]
 assert not matches(flat(products),flat(d['mult']))
 aw=list(map(sum,products));cv=[q/t for q,t in zip(aw,w0)]
 align=[p for p in permutations(range(6)) if not matches([aw[i]for i in p],d['aw'])and not matches([cv[i]for i in p],d['cv'])]
 assert align==[(1,2,3,4,5,0)]
 avg=sum(cv)/6;ci=(avg-6)/5;cr=ci/F('1.24')
 assert not matches([avg,ci,cr],['6.477','0.0955','0.077'])
 out['P21']=dict(row_sources=[i+1 for i in align[0]],average=str(avg),CI=str(ci),CR=str(cr),sums=list(map(str,aw)),ratios=list(map(str,cv)))
 # Late checks only.
 assert checked['P29']['literal']['compare']['GM']['inside']==5
 assert all(accepts(z(prod(row)).root(5),s)for row,s in zip(A('P29'),X['P29']['geomean']))
 assert matches(flat(column(A('P30'))),flat(X['P30']['normal']))==[16]
 out['P30']=dict(cell41=str(column(A('P30'))[3][0]))
 dump(pdir/'row-check.json',dict(unit=B,checks=out));print(json.dumps(out,ensure_ascii=False)[:1750])
if __name__=='__main__':main()
