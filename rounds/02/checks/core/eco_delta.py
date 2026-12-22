from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""A supplementary check from Table 8 as a graphic. It was not machine-readable in JATS."""
from eco_box import *
from itertools import product as cart
here=r/'environment'
D=load(here/'print.json')['P17']
assert not D['locked'] and D['doi']=='10.1007/s10661-023-11946-8'
N=11
a=[[F(s) for s in row]for row in D['A']]
assert all(F(t)==sum(col)for t,col in zip(D['colsum'],trans(a)))
V=lambda v:list(map(z,v))
def root_model(n,mat):
 raw=[z(prod(v)).root(n) for v in mat]
 w=normalize(raw)
 parts=[sum(col)*t for col,t in zip(trans(mat),w)]
 lam=sum(parts);ci=(lam-11)/10;cr=ci/z('1.51')
 return dict(geomean=raw,weights=w,lam=parts,summary=[sum(raw),lam,ci,cr])
def compare(x):
 fit={}
 for key,s in [('geomean',D['geomean']),('weights',D['weights']),('lam',D['lam']),('summary',['14.05','12.48','0.148','0.098'])]:
  fit[key]=sum(accepts(b,t)for b,t in zip(x[key],s,strict=True))
 return dict(matches=fit,**{k:certified(v)for k,v in x.items()})
def sharp():
 # Outcomes robust to half a printed last decimal without assuming reciprocal entries.
 outer=[[z(1)if i==j else bounds(u-F(1,200),u+F(1,200))for j,u in enumerate(row)]for i,row in enumerate(a)]
 first=prod(outer[0])
 assert first.lo>B and first.root(12).lo>z('3.035').hi and first.root(14).hi<z('3.025').lo
 lo,hi=first.root(13).cert()
 assert lo>=z('3.025').hi and hi<=z('3.035').lo
 x=root_model(13,a);y=root_model(11,a);assert sum(compare(x)['matches'].values())==37
 # Bound assembled lambda=sum_j w_j*colsum_j via a single quotient, using one common denominator.
 gm=[prod(row).root(11) for row in outer]
 tot=sum(t*sum(col)for t,col in zip(gm,trans(outer)))
 ci=(tot/sum(gm)-N)/10/z('1.51')
 # Tighten each fractional bound by fixing the signs at the extrema of a linear fractional mean.
 def end(take_max):
  c=[sum(col)for col in trans(outer)]
  keys=sorted((t.hi if take_max else t.lo,x.lo,x.hi)for t,x in zip(c,gm))
  candidates=[]
  for k in range(N+1):
   weights=[(lo if (j<k)==take_max else hi)for j,(_,lo,hi)in enumerate(keys)]
   candidates.append(F(sum(v*row[0]for row,v in zip(keys,weights)),sum(weights)*B))
  return (max if take_max else min)(candidates)
 cr=(bounds(end(False),end(True))-N)/10/z('1.51')
 assert cr.hi<z('.1').lo
 return dict(first={n:first.root(n).cert()for n in [12,13,14]},cr11=cr.cert(),uncoupled=ci.cert(),tested={'11':compare(y),'13':compare(x)})
levels=((0,4,6,10),(0,4,7,10),(0,10),(0,10),(0,3,8,10),(7,),(10,),(0,3,5,7,10),(0,10),(0,10),(0,10))
def grade(row,elev,road):
 # Published input surface-water distances are treated as a single C3 attribute.
 g,u,s,v,e,soil,sl,d,l,p,t=row
 assert 2<g<8 and 0<=u<10000 and 0<s<1000 and 5<e<10 and 0<=v and 0<d<1000
 assert g!=5 and u!=5000 and v!=1000 and p!=300 and t!=500
 out=(0 if g<5 else 4,0 if u<5000 else 10,0,10*int(v>1000),
      3 if e<7 or (e==7 and not elev) else 8,soil,sl,7*int(d>500 or (d==500 and road)),l,10*int(p>300),10*int(t>500))
 assert all(x in values for x,values in zip(out,levels))
 return out
def inputs():
 for bits in cart([0,1],repeat=4):
  yield bits,[grade(row,dict(zip([1,4,5],bits[:3])).get(j,0),bits[-1])for j,row in enumerate(D['sites'])]
weights=[[int(F(s)*1000)for s in D[k]]for k in ['weights','rsw','srs']]
labels=trans([u[:3]for u in D['classes']])
assert all(min(u[:3])==u[-1]for u in D['classes'])
def score(W,data):return [[dot(v,row)for row in data]for v in W]
def cuts(scores):
 return [(max(q for q,y in zip(row,cls)if not y),min(q for q,y in zip(row,cls)if y))for row,cls in zip(scores,labels)]
def dominant(W,points):
 # Disjoint incorrect orders (RSW). Even a change in an arbitrary class or input can fix at most one of these pairs.
 s=score(W,points)
 def gap(k,ii,jj):
  i,j=ii-1,jj-1
  assert labels[k][i]==0 and labels[k][j]==1
  err=sum(abs(u-v)for u,v in zip(points[i],points[j]))
  return 2*(s[k][i]-s[k][j])-err
 diff=[gap(1,*e)for e in [(1,2),(3,5),(7,8),(3,2),(4,2),(7,2),(1,5),(7,5)]]
 assert min(diff)>0
 # Thus any shared 3-entry correction must involve sites 2 and 5 plus one of 7 or 8.
 # Increasing site 2 with one arbitrary valid input cannot beat site 7 in SRS.
 # It can beat unmodified 8 in SRS only with score 10 in the first column.
 for k,lv in enumerate(levels):
  for g in lv:
   x=list(points[1]);x[k]=g
   for j in [6,7]:
    if j==7 and k==0 and g==10:continue
    delta=dot(W[2],points[j])-dot(W[2],x)
    assert 2*delta>sum(abs(a-b)for a,b in zip(points[j],x))
 return min(diff)

def options(s,i,row):
 for k,lst in enumerate(levels):
  for v in lst:
   if v==row[k]:continue
   val=tuple(t[i]+w[k]*(v-row[k])for t,w in zip(s,weights))
   yield (k+1,v),val
def solve():
 # All three-edit successes, after the preceding necessary conditions.
 alts=[];data={};restricted=Counter()
 for bits,p in inputs():
  s=score(weights,p);gap=dominant(weights,p)
  # For each printed vector find every empirical best single-cut label correction.
  def repairs(row,cls):
   err={tuple(i+1 for i,(n,y)in enumerate(zip(row,cls)) if (n>q)!=y)for q in [-1]+list(row)}
   d=min(map(len,err))
   return sorted(x for x in err if len(x)==d)
  rr=[repairs(row,cls)for row,cls in zip(s,labels)]
  assert [len(v[0])for v in rr]==[2,3,2]
  orders={}
  for n in (11,13):
   w0=root_model(n,a)['weights']
   sc=score([w0],p)[0]
   assert all(sc[j].lo>sc[i].hi for j in [0,2,6,7]for i in [1,4])
   assert sc[5].lo>max(sc[j].hi for j in range(8)if j!=5)
   orders[n]=certified(sc)
  ans=[]
  for ops in cart([z0 for z0 in options(s,1,p[1])if z0[0]==(1,10)],options(s,4,p[4]),options(s,6,p[6])):
   ts=[list(row)for row in s]
   for i,(op,vals)in zip([1,4,6],ops):
    for j,v in enumerate(vals):ts[j][i]=v
   edges=cuts(ts)
   if all(lo<hi for lo,hi in edges):
    ans.append([op for op,v in ops])
    alts.append((bits,ans[-1]))
    restricted[tuple(op[0]for op in ans[-1])]+=1
  data[''.join(map(str,bits))]=dict(grades=p,scores=s,pairs_half_unit_lower=gap,labels=rr,other_scores=orders,edits=ans)
 assert alts
 # Witness when all 7 m elevations fall in the upper bin, 500 m road in the lower.
 p=[row for bits,row in inputs()if bits==(1,1,1,0)][0]
 p=list(map(list,p))
 for i,v in [(1,10),(4,10),(6,0)]:p[i][0]=v
 witness=score(weights,p)
 assert all(lo<hi for lo,hi in cuts(witness))
 for n in (11,13):
  sc=score([root_model(n,a)['weights']],p)[0]
  assert max(v.hi for v,y in zip(sc,labels[0])if not y)<min(v.lo for v,y in zip(sc,labels[0])if y)
 return dict(rounding=sharp(),unit=B,settings=data,solutions=len(alts),distinct=len({str(a)for _,a in alts}),
             witness=dict(grades=p,scores=witness,cuts=cuts(witness)))
if __name__=='__main__':
 res=solve();dump(here/'delta-check.json',res)
 print(res['solutions'],res['distinct'],{k:len(v['edits'])for k,v in res['settings'].items()})
 print(res['witness']['cuts'])
 for k,x in res['rounding']['tested'].items():print(k,x['matches'],[sum(z)/(2*B)for z in x['summary']])
 print('CR11 box',[x/B for x in res['rounding']['cr11']])
