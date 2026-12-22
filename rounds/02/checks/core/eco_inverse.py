from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Identify a one-cell discrepancy in the six-factor example. Generate all 490314 histograms.
The inverse calculation uses only Tables 3, 6 and 10. CIP = three product coordinates.
"""
from eco_wind import *
def cip(t):
 x,y,h=t
 return 1-x*x,y,1-x*x-h*h
def geo(t):
 x,y,h=t
 return x,1-y*y,1-y*y-h*h
def permitted(p):
 a,y,c=p
 return 0<c.lo and (c-y*y).lo>=0 and (a-c).lo>=0 and a.hi<=B and y.lo>=0
def back(p):
 a,y,c=p
 return ((1-a).root(),y,(a-c).root())
def inverse(Y,position,U):
 others=[cip(x)for j,x in enumerate(Y)if j!=position]
 return tuple(u**6/prod(t)for u,t in zip(cip(U),trans(others)))
def histograms(vals,n=15):
 def walk(i,left,seq,a,b0,c):
  if i==8:
   x,y,h=vals[i][left]
   yield seq+(left,),a*x,b0*y,c*h
   return
  for t in range(left+1):
   x,y,h=vals[i][t]
   yield from walk(i+1,left-t,seq+(t,),a*x,b0*y,c*h)
 yield from walk(0,n,(),1,1,1)
def bins(swapped):
 bins=[]
 for x,y,h in L:
  if swapped:x,y=y,x
  X=[t*k for t,k in zip(geo((x,y,h)),(10,100,100))]
  assert all(v.denominator==1 and v>0 for v in X)
  bins.append([tuple(int(v)**i for v in X)for i in range(16)])
 return bins
def possible(p0):
 # True simplex input guarantees nonnegative coordinates. Require the whole inverse box to be real.
 t=back(p0)
 return [((k.lo*m)**15//B**15,ceil((k.hi*m)**15,B**15))for k,m in zip(geo(t),(10,100,100))]
def main():
 A,S=matrices(V0);i=1;raw=S[i];L0=D['down'][i][:3]
 U=[bounds(F(x)-wid(x),F(x)+wid(x))for x in L0]
 # One exact compatible output U* obtained from the source C2,C3 at position C2,C4.
 u0=final(replace(S,(1,3),(1,2)))[i][:3]
 result={};inv={}
 for j in range(6):
  if j==i:continue
  inp=inverse(raw,j,u0)
  assert permitted(inp)
  T=[row[:] for row in S];T[i][j]=back(inp)
  assert not verify10(final(T))
  inv[j]=possible(inverse(raw,j,U))
  result[j+1]=dict(witness=certified(back(inp)),candidate_range=inv[j],passed=0,reverse=0,exact=[],linked=[])
 cuts={j:inv[j]for j in inv}
 n=0
 for flip in [False,True]:
  target=[(j,*cuts[j])for j in inv]
  for hist,x,y,h in histograms(bins(flip)):
   n+=1
   for j,(xa,xb),(ya,yb),(ha,hb)in target:
    if not (xa<=x<=xb and ya<=y<=yb and ha<=h<=hb):continue
    v=result[j+1];v['passed' if (i>j)==flip else 'reverse']+=1
    si,above,below=first(hist)
    T=[row[:] for row in S];T[i][j]=below if flip else above
    if verify10(final(T)):continue
    v['exact'].append((flip,hist))
    if accepts(1/si if flip else si,D['A'][i][j]):v['linked'].append(hist)
 assert n==2*math.comb(23,8)
 assert sum(len(p['exact']) for p in result.values())==1
 assert result[4]['exact']==[(False,V0[5])]and not any(v['linked'] for v in result.values())
 print([(k,x['passed'],x['reverse'],len(x['exact']),len(x['linked']),x['exact'][:2])for k,x in result.items()])
 print('C2C3',V0[5], 'C2C4',V0[6])
 dump(base/'wind-inverse.json',dict(unit=B,n_histograms=math.comb(23,8),target=result))
if __name__=='__main__':main()
