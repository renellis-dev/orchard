from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Check the public-facing tables from local numerical inputs. No access to article text."""
from functools import lru_cache
from datetime import date
def visit(A):
 n=len(A)
 @lru_cache(None)
 def dist(S,i):
  if not S:return A[0][i]
  return min(dist(S^(1<<k),k)+A[k][i] for k in range(1,n)if S>>k&1)
 all0=(1<<n)-2
 v=[dist(all0^(1<<i),i)for i in range(1,n)]
 return min(z+A[k][0]for k,z in enumerate(v,1)),v
def length(A,S):
 assert sorted(S[:len(A)])==list(range(len(A))) and S[0]==0
 return sum(A[i][j] for i,j in zip(S,S[1:]))
def routes():
 d=load(r/'discovery/N044.json')
 M=d['matrix'];n=len(M)
 assert d['weight_kg']==86<=d['capacity_kg']==100 and n==11
 A=[[M[max(i,j)][min(i,j)]for j in range(n)]for i in range(n)]
 assert length(A,[0]+d['reported']['nearest_neighbor']['sequence']+[0])==1214
 assert visit(A)[0]==length(A,[0]+d['winners'][0]+[0])==1188
 v=load(r/'feedback/V017.json')
 M=v['matrix']
 assert length(M,[i-1 for i in v['sequence']])==1920
 for key,case in v['tests'].items():
  A=[[M[i][j]if key=='printed'or M[i][j]==M[j][i] else 10**6 for j in range(16)]for i in range(16)]
  closed,last=visit(A)
  S=[i-1 for i in case['open']['path']]
  assert last[11]==length(A,S)==1830 and S[-1]==12
  assert closed==length(A,[i-1 for i in case['closed']['path']])==2680
 print('N044 1214 -> 1188 (tenths); V017 1920 -> 1830 open, 2680 closed (m)')
def cohorts():
 rows=list(csv.DictReader(io.StringIO(read(o/'screening.csv'))))
 assert len(rows)==len({d['id']for d in rows})==len({d['doi']for d in rows})==200
 assert Counter(x['phase']for x in rows)==dict(frozen=47,tie=9,unreviewed=144)
 for b,(n,hit,audit)in zip('ABCD',[(8,5,1),(6,6,1),(11,8,2),(10,8,0)]):
  z=[x for x in rows if x['block']==b]
  assert len(z)==50
  picked=[x for x in z if x['selected']not in ('X','')]
  extra=[x for x in z if x['selected']=='X']
  assert (len(picked),sum(int(v['primary']) for v in picked),len(extra),sum(int(v['primary'])for v in extra))==(n,hit,3,audit)
  for method in ('KS'if b in 'AB'else 'KSR'):
   assert {x['id']for x in z if method in x['selected']}=={x['id'] for x in z if x[method] and int(x[method])<=4}
 for a,score in zip('KSR',[15,11,6]):
  assert sum(int(x['primary'])for x in rows if a in x['selected'])==score
 assert sorted(q['id']for q in rows if q['secondary']=='1')==['N044','N069','V017']
 dates={q[0]:q[2]for q in load(r/'uptake/events.json')}
 assert [int((date.fromisoformat(dates[k])-date.fromisoformat(dates['tpb'])).days)for k in ['qisgreedy','acquacommit','acqua','qiskit','mcc']]==[191,402,424,466,811]
 assert min(q['published_at']for q in load(r/'uptake/acqua-index.json')['data'])[:10]==dates['acqua']
 assert len(load(r/'uptake/release-clock.json')['records'])+len(load(r/'uptake/release-terra.json')['records'])==171
 print('screening 27/35, 4/12; LF dates 402/424/466/811 days from Table S2')
if __name__=='__main__':cohorts();routes()
