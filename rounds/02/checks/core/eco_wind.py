from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Wang, Nguyen & Dang (2022), Tables 3, 6–10. Test inferred arithmetic, not authors' programs."""
from eco_box import *
from itertools import combinations,permutations
base=r/'environment'
D=load(base/'print.json')['P15']
assert D['doi']=='10.1038/s41598-022-08257-2'
L=list(map(lambda row:tuple(map(F,row)),D['levels']))
J=list(map(F,D['scale']))
assert J==[9,7,5,3,1,F(1,3),F(1,5),F(1,7),F(1,9)]
pairs=list(combinations(range(6),2));cells=list(permutations(range(6),2))
V0=tuple(tuple(row)for row in D['counts'])
assert len(V0)==15 and all(len(row)==9 and sum(row)==15 and min(row)>=0 for row in V0)
def cell(i):return 'C%d,C%d'%(i[0]+1,i[1]+1)
def ctr(xs):return [v.mid()for v in xs]
def exactGM(xs):
 xs=list(xs);return z(prod(xs)).root(len(xs))
@lru_cache(None)
def first(count):
 # First aggregate individual triples by the displayed SWGM, both directions.
 seq=[v for v,n in zip(L,count) for _ in range(n)]
 assert len(seq)==15
 si=exactGM(s for s,n in zip(J,count)for _ in range(n))
 def agg(data):
  x,y,h=zip(*data)
  u=exactGM(1-v*v for v in y)
  v=exactGM(1-a*a-b*b for a,b in zip(y,h))
  return (exactGM(x),(1-u).root(),(u-v).root())
 return si,agg(seq),agg((y,x,t)for x,y,t in seq)
def matrices(counts):
 idx=range(6)
 sf=[[tuple(map(z,L[4]))for _ in idx]for _ in idx]
 a=[[z(1)for _ in idx]for _ in idx]
 for (i,j),row in zip(pairs,counts,strict=True):
  a[i][j],sf[i][j],sf[j][i]=first(row)
  a[j][i]=1/a[i][j]
 return a,sf
def classical(a):
 sums=[sum(c)for c in trans(a)]
 nmat=[[x/s for x,s in zip(row,sums)]for row in a]
 avg=[sum(row)/6 for row in nmat]
 out=[dot(row,avg)for row in a]
 cv=[x/r for x,r in zip(out,avg)]
 lam=sum(cv)/6;ci=(lam-6)/5;cr=ci/z('1.24')
 return dict(colsum=sums,normal=nmat,weights=avg,aw=out,cv=cv,lam=lam,ci=ci,cr=cr)
def diff(raw,include_A=False):
 cls=classical(raw)
 bad=[];num=0
 for k in ['colsum','normal','weights','aw','cv']+(['A'] if include_A else []):
  for i,row in enumerate(D[k]):
   got=(raw if k=='A'else cls[k])[i]
   if isinstance(row,str):row,got=[row],[got]
   for j,(s,t)in enumerate(zip(row,got,strict=True)):
    num+=1
    if not accepts(t,s):bad.append([k,i+1,j+1,s,t.mid()])
 return dict(checked=num,failed=bad)
def swamcoords(data):
 x,y,p=zip(*data)
 a=gm(1-u**2 for u in x)
 c=gm(1-u**2-v**2 for u,v in zip(x,p))
 return (1-a).root(),gm(y),(a-c).root()
def crisp(x,y,p):return 10*abs((3*x-p/2)**2-(y/2-p)**2).root()
@lru_cache(None)
def rowW(data):
 x,y,p=swamcoords(data)
 return x,y,p,crisp(x,y,p)
def final(sf):
 d=[rowW(tuple(row))for row in sf]
 w=normalize([row[-1]for row in d])
 return [row+(q,)for row,q in zip(d,w)]
def verify9(sf):
 return [cell((i,j))for i in range(6)for j in range(6)
         if not all(accepts(t,s)for t,s in zip(sf[i][j],D['triples'][i][j],strict=True))]
def verify10(out):
 fail=set()
 for i,(p,q) in enumerate(zip(out,D['down'],strict=True)):
  for j,(h,s)in enumerate(zip(p,q,strict=True)):
   if not accepts(h,s):fail.add((i,j))
 return sorted(fail)
def replace(sf,target,source):
 i,j=target;k,h=source
 ret=[row[:] for row in sf];ret[i][j]=sf[k][h]
 return ret
def fit(sf):
 # Only Table 10 numerics enter these constraints. No lookup into the reported Table 9 here.
 tests={'weights':[4],'scores':[3],'triples':[0,1,2],'all':list(range(5))}
 ret={k:[]for k in tests}
 for tgt,src in permutations(cells,2):
  bad=verify10(final(replace(sf,tgt,src)))
  for name,idx in tests.items():
   if all(j not in idx for i,j in bad):ret[name].append([cell(tgt),cell(src)])
 return ret
def compare(data):
 s=classical(data[0]);sf=data[1]
 raw=diff([[z(v)for v in row]for row in D['A']])
 full=diff(data[0],True)
 assert all(accepts(s[name],v)for name,v in [('lam','6.435'),('ci','0.087'),('cr','0.070')])
 assert len(raw['failed'])==9 and not full['failed'] and full['checked']==96
 model=fit(sf)
 assert model['all']==[['C2,C4','C2,C3']]
 dup=replace(sf,(1,3),(1,2))
 e0=final(sf);e1=final(dup)
 assert verify9(sf)==['C2,C4'] and not verify9(dup)
 assert not verify10(e1)
 return dict(unit=B,recompute_print=raw,from_counts=full,linear=[s[k].cert() for k in ('lam','ci','cr')],
             links=model,sf_expected=rvec(sf[1][3]),sf_other=rvec(sf[1][2]),bad10=verify10(e0),
             rows_direct=[certified(row)for row in e0],rows_duplicate=[certified(row)for row in e1],
             direct=[rvec(t)for t in e0],duplicate=[rvec(t)for t in e1])

def edit(counts,i,f,t):
 count=list(counts[i]);assert count[f]>0 and t!=f
 count[f]-=1;count[t]+=1
 return counts[:i]+(tuple(count),)+counts[i+1:]
def order(final_rows):
 sc=[row[3]for row in final_rows]
 v=sorted(range(6),key=lambda h:-sc[h].lo)
 assert all(sc[x].lo>sc[y].hi for x,y in zip(v,v[1:]))
 return ''.join(str(i+1)for i in v)
def scenario(counts):
 a,s=matrices(counts)
 cr=classical(a)['cr']
 d=final(s);e=final(replace(s,(1,3),(1,2)))
 return cr,order(d),order(e),d[1][3]-d[2][3],e[1][3]-e[2][3]
def sweep():
 x0=scenario(V0)
 print('initial',x0)
 assert x0[1]==x0[2]=='416235'
 obs=[];c=Counter()
 for k,cnt in enumerate(V0):
  for j,h in enumerate(cnt):
   if not h:continue
   for v in range(9):
    if j==v:continue
    x=edit(V0,k,j,v)
    cr,q,t,d,e=scenario(x)
    assert cr.hi*10<B and q in ('416235','416325')and t=='416235'
    c[(abs(v-j),q)]+=1
    obs.append(dict(pair=cell(pairs[k]),before=j+1,after=v+1,
                    size=abs(v-j),mass=h,cr=cr.cert(),direct=q,duplicate=t,gap0=d.cert(),gap1=e.cert()))
 assert sum(t['mass']for t in obs)==15*15*8
 flip=[t for t in obs if t['direct']!='416235']
 assert len(obs)==496 and len(flip)==24
 assert min(t['size']for t in flip)==2
 y=edit(edit(V0,5,2,8),5,3,8)
 cr,q,t,d,e=scenario(y)
 assert cr.hi*10<B and t=='416325'
 gap=lambda rows,k:min(s[k][0]for s in rows)/B
 return dict(distinct=len(obs),switch=len(flip),moved_mass=sum(s['mass']for s in flip),
             cr_range=[min(s['cr'][0]for s in obs)/B,max(s['cr'][1]for s in obs)/B],
             min_margin_adjacent=gap([t for t in obs if t['size']==1],'gap0'),
             min_margin_duplicated=gap(obs,'gap1'),min_margin=gap(obs,'gap0'),
             distance={i:[c[(i,'416235')],c[(i,'416325')]]for i in range(1,9)},
             two_changes=dict(pair=cell(pairs[5]),levels=[[3,9],[4,9]],cr=cr.cert(),other_gap=e.cert(),direct=q,duplicate=t),
             smallest=[s for s in flip if s['size']==2]),obs
def main():
 h=compare(matrices(V0))
 print(h['sf_expected'],h['sf_other'],{k:len(v)for k,v in h['links'].items()})
 h['changes'],obs=sweep()
 dump(base/'wind-check.json',h)
 dump(base/'wind-all.json',obs)
 print(h['changes'])
if __name__=='__main__':main()
