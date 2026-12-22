"""Blind reading notes to a per-paper, auditable witness. No rankings."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from screen import *
import bounds as ub
from fractions import Fraction as F
def asint(u,flags):
 s=u.strip().replace(',','').replace(' ','')
 if 'p'in flags:s=s.split('(')[0]
 if 'z'in flags and s in ('–','—','-'):return 0
 assert re.fullmatch(r'\d+(\.0+)?',s),repr(s)
 return int(F(s))
def spec(line):
 tabid,k,row,shift,p,kap,flags,tag=line.split(' ',7)
 num,t=map(int,tabid.split('.'));i=f'L{num:03}'
 j=int(row);n=int(k);d=doc(num);tbl=d['tables'][t-1]
 v=tbl['rows'];start=list(map(int,shift*n if len(shift)==1 else shift))
 assert len(start)==n
 step=2 if 'h'in flags else 1
 get=lambda e:asint(e,flags)
 try:
  x=[[get(v[j+z][start[z]+c*step])for c in range(n)]for z in range(n)]
  N,D,S,oa,K=ub.calc(x)
  R=list(map(sum,x));C=list(map(sum,zip(*x)))
  rc=[];cc=[];snote=[]
  if 'r'in flags:rc=[get(v[j+z][start[z]+n])for z in range(n)]
  if 'b'in flags:rc=[get(v[j+z][start[z]-1])for z in range(n)]
  if 'c'in flags:
   row0=j+n+int('u'in flags)
   u=int(flags[-1])if flags[-1].isdigit()else 1
   cc=[get(o1)for o1 in v[row0][u:u+n]];assert len(cc)==n
   if 'n'in flags or 'D' in flags:snote=[get(v[row0][u+n])]
  if 'u'in flags:assert list(map(get,v[j+n][1:n+1]))==[0]*n
  if 'z'in flags:assert rc==R and cc==C
  oaf=oa;weights=[]
  if 'w'in flags:
   weights=[v[j+z][start[z]+n+1]for z in range(n)]
   area=[F(x)for x in weights]
   oaf=sum(y*F(x[k][k],R[k]) for k,y in enumerate(area))/sum(area)
  def passes(tok,q):
   if tok=='-':return None
   a,b=ub.cell(tok);return a<=q<=b
  return dict(id=i,locator=tabid,table=tbl['label'],row0=j,starts=start,step=step,flags=flags,tag=tag,
   matrix=x,N=N,D=D,S=S,printed_oa=p,printed_k=kap,computed_oa=str(oa),computed_k=str(K),
   reported_rows=rc,reported_cols=cc,reported_corner=snote,
   bad_rows=[k+1 for k,v0 in enumerate(rc)if v0!=R[k]],bad_cols=[k+1 for k,v0 in enumerate(cc)if v0!=C[k]],
   corner_role=('trace?' if 'D'in flags else 'N' if snote else ''),weights=weights,comparison_oa=str(oaf),oa_ok=passes(p,oaf),k_ok=passes(kap,K))
 except Exception as err:
  print('problem',line,type(err),str(err)[:70]);raise
def matrices():
 lines=read(B/'matrix.txt').splitlines()
 data=sorted([spec(z) for z in lines if z],key=lambda t:t['id'])
 assert len(set(z['id']for z in data))==len(data)
 dump(B/'matrix.json',data)
 print('witnesses',len(data))
if __name__=='__main__':matrices()
