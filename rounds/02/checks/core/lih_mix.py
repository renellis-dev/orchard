from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

from lih_tiles import *
def buildH():
 # orientation r_i is the nonzero bit-vector separating the two elements of each coordinate half
 out={}
 for rr in product((1,2,3),repeat=4):
  for h in product((0,1),repeat=3):
   halves=(0,)+h
   halfmask=[[0,0],[0,0]]
   for side in range(2):
    base=[(s^side)*(1 if t!=1 else 2) for s,t in zip(halves,rr)]
    for bits in product(range(2),repeat=4):
     pos=sum((a^b*c)<<(6-2*i)for i,(a,b,c)in enumerate(zip(base,rr,bits)))
     halfmask[side][sum(bits)%2]|=1<<pos
   for i,j in product(range(2),repeat=2):
    out[rr+halves+(i,j)]=halfmask[0][i]|halfmask[1][j]
 assert len(set(out.values()))==len(out)==2592 and all(x.bit_count()==16 for x in out.values())
 return out
def mixed_solutions(available,goal):
 by=[[]for i in range(256)]
 for t,m in available.items():
  v=m
  while v:
   q=v&-v;v-=q;by[q.bit_length()-1].append(t)
 def rec(z,p,h):
  if not z:yield p,h;return
  if len(h)>4:return
  i=(z&-z).bit_length()-1
  for ind in by[i]:
   v=available[ind]
   if v&z!=v:continue
   if len(ind)==2:yield from rec(z^v,p+(ind,),h)
   else:yield from rec(z^v,p,h+(ind,))
 return rec(goal,(),())
def coverage_loss(p,h):
 # Use all signed images (36 bits per side).
 def test(i,offset):
  s=set()
  for e in p:
   for a,b in comb(range(4),2):
    s.add(((a,b),tuple(sorted([P[e[i]][a],P[e[i]][b]]))))
  for e in h:
   for b in (0,1):
    s.add(tuple(tuple(t for t in range(4)if int(t not in (0,e[q]))==b^e[4+q]) for q in (offset,offset+1)))
  assert len(s)%4==0
  return 9-len(s)//4
 return (test(0,0),test(1,2))
def search_all():
 H=buildH()
 AC=dict(families(1,True));AD=dict(families(2))
 hist=defaultdict(Counter);examples={};seen=set();dirs=defaultdict(Counter)
 for a,ac in AC.items():
  for b,ad in AD.items():
   if a&b or a|b in seen:continue
   seen.add(a|b)
   hs={t:m for t,m in H.items()if not m&(a|b)}
   ps={t:m for t,m in tiles[0].items()if not m&(a|b)}
   if len(ps)<4 or len(hs)+len(ps)<8:continue
   for p,h in mixed_solutions(ps|hs,U^a^b):
    if len(h)not in (0,2,4):continue
    aa,bb=coverage_loss(p,h);loss=aa+bb
    dirs[len(p)][f'{9-aa}_{9-bb}']+=1
    hist[len(p)][loss]+=1
    if len(p) not in examples or examples[len(p)]['loss']>loss:
     examples[len(p)]=dict(ab=p,ac=ac,ad=ad,h=h,loss=loss)
 print(dict(hist))
 return dict(hist=hist,examples=examples,distinct=len(seen),directions=dirs)
if __name__=='__main__':dump(r/'lih/mixed.json',search_all())
