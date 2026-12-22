from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
"""Check the raw support, geometry and totals of the 15-deletion proof.
This file alone does not run the large packing enumeration. --sweep runs it.
"""
import lih_structure as p
from lih_eleven import C,checks,bits,each,eq,pat,from_input,planes
from itertools import product,combinations
from functools import reduce
import operator,shutil,subprocess
dd=r/'lih15'
keys=['44','45','51','52','53','54','60','61','62','63','70','71','72','80','81','90']
def core_masks():
 # No use of a coloring solver. Derive the core v core polar form and match all peripheral tests.
 words=[p.prod([4*p.core[u]+j for j,u in enumerate(row)])for row in C]
 known=set(p.known)
 assert set(words)<=known and len(set(words))==256
 assert from_input()['ordinary']==256
 # All cross singles have the stated supports (two equal special letters).
 terms=[]
 for a,b in [(0,2),(0,3),(1,2),(1,3)]:
  for i,j,s in product(range(4),range(4),(3,4)):
   t=p.prod([4*(p.core[i]if k==a else p.core[j]if k==b else s)+k for k in range(4)])
   assert t in known
   terms.append((a,b,i,j,s,t))
 for row,col in combinations(terms,2):
  a,b,i,j,s,q=row;x,y,k,l,d,v=col
  if (a,b)==(x,y):
   assert p.parity(q,v)==((i==k)^(j==l))
  if {(a,b),(x,y)} in ({(0,2),(0,3)},{(0,2),(1,2)},{(1,3),(0,3)},{(1,3),(1,2)}):
   assert p.parity(q,v)==(((i==k)if a==x else (j==l))^(s==d))
 # Eight-bit polar normals are the unique translations representing the affine tests.
 def Q(i):return ((i|(i>>1))&85).bit_count()%2
 def B(i,j):return Q(i^j)^Q(i)^Q(j)
 S={}
 for u in range(256):
  a=bits(i for i in range(256)if B(i,u))
  S[a]=u;S[a^(2**256-1)]=u
 assert len(S)==512
 binaries=[]
 for edge in (0,2):
  for i,j in product(combinations(range(4),2),repeat=2):
   t=p.prod([4*p.core[c]+edge for c in i]+[4*p.core[c]+edge+1 for c in j])
   assert t in known
   mask=bits(h for h,x in enumerate(words)if p.parity(t,x))
   u=S[mask];assert Q(u)==0
   binaries.append((t,u))
   for a,b,k,l,s,x in terms:
    assert p.parity(t,x)==((k in (i if a==0 else j))if edge==0 else(l in(i if b==2 else j)))
 for (t,u),(v,h)in combinations(binaries,2):
  assert p.parity(t,v)==B(u,h)
 assert len(set(t for *_,t in terms)|set(v for v,u in binaries))==200
 return dict(cross=len(terms),binary=len(binaries),pairs=math.comb(len(binaries),2))
def geometry():
 # Rebuild all flats from totally singular subspaces instead of the constructor in the sweep.
 D,extra=planes()
 G=extra+[q for d in D.values()for q in d]
 assert len(set(G))==4320 and all(v.bit_count()==16 for v in G)
 # Each extra projects uniformly to AB,CD. Each full group is P,P; H,H; or L/M.
 sizes=Counter()
 for tile in G:
  Q1=[Counter((C[i][a],C[i][b]) for i in each(tile))for a,b in combinations(range(4),2)]
  shape=tuple(map(len,Q1));sizes[shape]+=1
  for q in Q1:
   assert len(set(q.values()))==1 and len(q)in(4,8,16)
   if len(q)<16:assert set(q) in pat
  if shape[0]<16:assert shape[1:5]==((16,)*4 if shape[0]==4 else (8,)*4)
  else:assert shape[5]==16
 assert set(sizes)=={(4,16,16,16,16,4),(16,4,16,16,4,16),(16,16,4,4,16,16),(8,)*6}
 return {str(k):v for k,v in sizes.items()}
def summary(log):
 rows={}
 for line in log.strip().splitlines():
  p=line.split()
  key=p[0];assert key in keys and key not in rows
  counts=list(map(int,p[-23:-1]))
  assert len(counts)==22 and counts[-2:]==[0,0]
  rows[key]=dict(reps=int(p[1]),pairs=counts[0],packed=dict((str(i),n)for i,n in enumerate(counts[4:20])if n),total=sum(counts[4:20]))
 assert sorted(rows)==keys
 return dict(rows=rows,reps=sum(q['reps']for q in rows.values()),pairs=sum(q['pairs']for q in rows.values()),leaves=sum(q['total']for q in rows.values()))
def first():
 out={}
 for key in keys:
  out[key]={}
  for d1,suffix,sel in [(dd,'',range(9,16)),(dd/'eight','-3-8',[8]),(dd/'zero','-4-0',[0])]:
   f=d1/('log-'+key+suffix+'.txt')
   if not f.exists():continue
   a=list(map(int,read(f).splitlines()[-1].split()[1:]))
   assert len(a)==48
   for i in sel:
    if a[12+i]:out[key][str(i)]=a[12+i]
   assert a[45]==(16 if key=='62' and d1!=dd/'zero' else 0)
   if a[45]:
    w1=load(d1/('weak-'+key+suffix+'.json'))
    assert len(w1)==16 and sum(q['passed']for q in w1)==0
 return out
def check():
 info=core_masks();shape=geometry();d=summary(read(dd/'second-44.txt'))
 print('raw',info,shape)
 if '--compare'in sys.argv:
  aa=first()
  assert aa=={k:q['packed']for k,q in d['rows'].items()}
  print('All sectors match the separate packing program.')
 print('profiles',d['reps'],'pairs',d['pairs'],'packings',d['leaves'])
 if '--sweep'in sys.argv:
  cmd=shutil.which('pwsh')
  if not cmd:raise SystemExit('Install PowerShell 7.4+ separately for this optional check.')
  proc=subprocess.run([cmd,'-NoLogo','-NoProfile','-NonInteractive','-File',str(w/'lih15_sweep.ps1')],check=True,stdout=subprocess.PIPE,text=True,encoding='utf8',errors='replace')
  assert d==summary(proc.stdout)
  print('Full fresh sweep agrees with reference counts.')
 dump(dd/'recomputed.json',dict(support=info,geometry=shape,full='--sweep'in sys.argv,**d))
if __name__=='__main__':check()
