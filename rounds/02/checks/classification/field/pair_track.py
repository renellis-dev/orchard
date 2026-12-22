from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from history import *
def track():
 # Rows are reference categories. Same observation subset for all algorithms.
 tab=[];cert={}
 for d in range(19):
  R=[415,176-d,60,8,0];T=[ [fast(list(t))for t in crop(fold(a),R)]for a in raw[:3]]
  for i,j in combinations(range(3),2):
   pair=names[i]+'-'+names[j]
   Z=exactscans(T[i],T[j],659-d)
   q=dict(removed=d,pair=pair,n_tables=Z['total'],lt=Z['sign'][0],eq=Z['sign'][1],gt=Z['sign'][2])
   for t,a in enumerate(('paired_low','paired_high','ind','strat_low','strat_high')):
    q[a+'_min']=Z['z_at_lo'][t];q[a+'_max']=Z['z_at_hi'][t];q[a+'_ns']=Z['below'][t]
   tab.append(q);cert[str(d)+'/'+pair]=Z
  print(d, [tuple(round(u[t],4)for t in ('paired_low_min','paired_high_max'))for u in tab[-3:]],flush=True)
 table(r/'field/pairing.csv',tab);dump(r/'field/pairing.json',serial(cert))
if __name__=='__main__':track()
