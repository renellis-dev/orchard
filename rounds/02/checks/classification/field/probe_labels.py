"""Blind reading notes to a per-paper, auditable witness. No rankings."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from probe_read import *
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
 num,t=map(int,tabid.split('.'));i=ident(num)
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

def analyze(q):
    A=q['matrix'];p=q['printed_oa'];kap=q['printed_k']
    N,D,S,x,y=ub.calc(A)
    assert [N,D,S]==[q['N'],q['D'],q['S']]
    assert x==F(q['computed_oa']) and y==F(q['computed_k'])
    assert q['comparison_oa']==q['computed_oa'] and (p!='-' or kap!='-')
    def dif(v,a):
        if v=='-':return None,False,False
        l,h=ub.cell(v)
        diff=abs((l+h)/2-a)
        return str(diff),diff>(h-l)/2 and diff>F(1,100),diff>(h-l)/2
    da,b1,u=dif(p,x);dk,b2,v=dif(kap,y)
    b3=p!='-' and kap!='-' and not ub.box(len(A),*ub.cell(p),*ub.cell(kap))
    margins=[abs(i-j)for first,second in ((q['reported_rows'],map(sum,A)),(q['reported_cols'],map(sum,zip(*A))))if first for i,j in zip(first,second,strict=True)]
    g=max(margins,default=0);b4=100*g>N
    flags=''.join(k for k,x in zip('AKBR',[b1,b2,b3,b4]) if x)
    return dict(da=da,dk=dk,oe=u,ke=v,biggest=g,flagsQ=flags,Q=int(bool(flags)))

def getdata():
    return sorted([spec(v)for v in read(B/'matrix.txt').splitlines()if v],key=lambda q:q['id'])
def all_labels(data,part=False):
    inventory={v['id']:v for v in data}
    assert len(data)==len(inventory)
    exc=read(B/'exclusions.txt').splitlines()
    excluded={ident(int(v.split()[0])):v.split(' ',1)[1] for v in exc}
    assert not set(inventory)&set(excluded) and len(exc)==len(excluded)
    counts=sorted(set(inventory)|set(excluded))
    assert counts==[ident(i)for i in range(1,len(counts)+1)]
    if not part:assert set(counts)=={ident(i)for i in pool}
    labels=[]
    for t,i in enumerate(counts,1):
        d=doc(t)
        ans=inventory.get(i)
        note=ans['table']+' '+ans['tag']if ans else excluded[i]
        source=('primary'if orig(t).exists()else 'retry')if d else 'na'
        assert bool(d) or (not ans and '未获得' in note)
        labels.append(dict(id=i,source=source,tables=len(d['tables'])if d else None,
            hash=sha(path(t))if d else None,parsed=sha(anno(t))if d else None,reason=note,
            M=int(bool(ans))if d else None,**(analyze(ans)if ans else dict(Q=0 if d else None))))
    return labels

def seal():
    assert (B/'rank.lock.json').exists() and not (B/'labels.lock.json').exists()
    assert (B/'retry.lock.json').exists()
    data=getdata()
    labels=all_labels(data)
    for t in labels:
        if t['source']=='primary':
            assert t['parsed']==sha(A/'blind'/(t['id']+'.json'))
    dump(B/'matrix.json',data);dump(B/'labels.json',labels)
    lock=dict(at=now(),n=len(labels),
              files={i:sha(B/i)for i in ['start.json','protocol.md','pool.lock.json','rank.lock.json','retry-plan.lock.json','retry.lock.json','readnotes.md','matrix.txt','exclusions.txt','matrix.json','labels.json']},
              code={i:sha(w/i)for i in ['field/probe_read.py','field/probe_labels.py','field/bounds.py','field/screen.py','field_scope.py']})
    dump(B/'labels.lock.json',lock)
    print(lock['at'],lock['n'],sha(B/'labels.json'))
if __name__=='__main__':seal()
