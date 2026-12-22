"""Secondary checks against the descriptions at .6 and 1 deg; data taken from v1."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from hip_verify import *
def follow(q,P100):
 same=[];grow=[];merge=[];extra=[];captured={}
 for j,(g,L)in enumerate(zip(P100['core'],P100['groups']),1):
  ids=[e for e,b in enumerate(q['P']['core'],1) if set(b)&set(g)]
  if not ids:extra.append([j,len(L)])
  elif len(ids)>1:merge.append([ids,len(L)])
  else:
   z=q['P']['groups'][ids[0]-1];n=len(L)-len(z)
   if L==z:same.append(ids[0])
   else:
    grow.append([ids[0],n,len(set(z)-set(L))])
    captured[ids[0]]=len(set(L)-set(z))
 return dict(same=same,grow=grow,merge=merge,extra=extra,captured=captured)
def choices(X):
 ties=X['ties']
 for alloc in itertools.product(*ties.values()):
  # Check the order constraints for assigning each border to the first group.
  arcs={(a,b)for a,vals in zip(alloc,ties.values()) for b in vals if b!=a}
  while arcs:
    roots={a for a,b in arcs}-{b for a,b in arcs}
    if not roots:break
    arcs={(a,b) for a,b in arcs if a not in roots}
  if arcs:continue
  G=[set(g)-set(ties)for g in X['groups']]
  for i,t in zip(ties,alloc):G[t-1].add(i)
  yield dict(zip(ties,alloc)),dict(X,groups=[sorted(g)for g in G])
def check(summary):
 extra=sorted(n for _,n in summary['extra'])
 merge=summary['merge']
 captured=summary['captured']
 values={
 'n19':len(extra)==19,
 'fusions':[a for a,b in merge]==[[6,7],[10,11,12,13,14,15,17],[18,20],[22,23],[28,29]],
 'f135':merge[1][1]==135,
 'E26':captured.get(26)==12,
 'six':summary['same']==[1,2,4,9,27,32],
 'two':captured.get(3)==8 and captured.get(16)==9,
 'ten':sum(0<h<=3 for h in captured.values())==10,
 'types':all(i in (6,7)for i in extra[:-3])and extra[-3:]==[8,9,10],
 'small':min(extra)>=6,'target_max':max(extra)<=10
 }
 return values
def run(d):
 R=load(d/'sky-results.json')['groups']
 H=raw(d/'nasa-main.tdat.gz')
 E=angles(H)[0]
 dec,I,J=inputs(H)
 lo=dec|{34371};hi=J-{17489,37653}
 def at(I,k):return classification(I,E,(k*(D//100))**2,6)
 sub=at(lo,60)
 assert sub==at(hi,60) and sub['groups']==R['P60']['groups'] and not sub['ties']
 # Use a manual transcription, order preserved by the JSON parser.
 printed=list(load(d/'recheck.json')['table3']['rows'].values())
 assert len(printed)==21
 gaps={j:[sorted(set(g)-set(h)),sorted(set(h)-set(g))]for j,(g,h)in enumerate(zip(printed,sub['groups']),1)if g!=h}
 assert gaps=={14:[[],[35415]],21:[[42340],[43240]]}
 assert 42340 not in J
 A=set(sum(printed,[]))-{42340}|{43240}
 low=arrival(lo,E,6);high=arrival(hi,E,6)
 assert low[35415][0]<high[25600][0] and 25600 in A
 assert 35415 not in A and 35415 in lo
 notes=dict(critical={35415:low[35415],25600:high[25600]},discrepancies=gaps)
 cover=at(hi,100)
 active=sorted(set(sum(cover['groups'],[]))-lo)
 assert active==[32390,39431,43179,46372]
 frozen=at(I,100)
 target={'n19','fusions','f135','E26','small','target_max'}
 profiles=[];hist=Counter();admissible=[];total=0;hitE26=[]
 for b in itertools.product([0,1],repeat=4):
    keep={i for i,x in zip(active,b)if x}
    row=at(lo|keep,100)
    assert row==at(hi-(set(active)-keep),100)
    alt=[];ncase=math.comb(42,16-len(keep))
    for chosen,v in choices(row):
        s=follow(R,v);t=check(s);total+=1
        missing=[k for k,v0 in t.items()if not v0]
        hist.update([tuple(missing)])
        if t["types"] and t["n19"]:hitE26.append(int(s["captured"][26]))
        if all(t[key]for key in target):
            admissible.append([sorted(keep),chosen,s,missing])
        alt.append(missing)
        assert not all(t[k]for k in ['n19','E26','types'])
    profiles.append(dict(kept=sorted(keep),inputs=ncase,n=row['n'],clusters=row['nsets'],orders=len(alt),
                        best=min(map(len,alt)),ties=row['ties']))
 assert sum(v['inputs']for v in profiles)==math.comb(46,16)
 assert admissible and all(x[0]==[39431,46372]for x in admissible)
 result=dict(hitE26=hitE26,at60=notes,active100=active,default100=follow(R,frozen),trials=profiles,
       count=total,close=admissible,best_misses=min(map(len,hist.keys())),hist=[(k,v)for k,v in hist.items()])
 return result
if __name__=='__main__':
 if not __debug__:raise SystemExit('Run without -O')
 d=Path(sys.argv[1])if len(sys.argv)>1 else here/'data'
 a=run(d);confirm(a,load(d/'secondary.json'))
 print('PASS additional comparisons',a['count'],'assignments')
