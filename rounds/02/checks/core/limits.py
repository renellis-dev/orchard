from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *

"""Finite-pool partial identification. Review decisions cannot be extrapolated to unseen records."""
from fractions import Fraction
def run():
 rows=list(csv.DictReader(io.StringIO(read(o/'screening.csv'))))
 z=load(r/'screen-summary.json')
 assert len({v['doi'] for v in rows})==200
 pop={i:sum(x['phase']==i for x in rows)for i in ['frozen','tie','unreviewed']}
 bounds={}
 # report the lower and upper count among all 165 rejects, at each stage
 for phase in ['frozen','post_tie']:
  q=[x for x in rows if x['selected']in ('','X')]
  known=[x['primary']or(x['post_tie_primary']if phase=='post_tie' else '')for x in q]
  lo=known.count('1');hi=lo+known.count('')
  bounds[phase]=dict(rejected=len(q),hits=[lo,hi],possible_recall=[str(Fraction(27,27+hi)),str(Fraction(27,27+lo))])
 reviews={a:dict(selected=[x['id']for x in rows if a in x['selected']],only=[x['id']for x in rows if a==x['selected']],positive_only=[x['id']for x in rows if a==x['selected'] and x['primary']=='1'])for a in 'KSR'}
 v=z['total_diff']
 expected=Fraction(sum(int(d)*p for d,p in v.items()),sum(v.values()))
 assert expected==Fraction(47,15)
 # Sensitivity to deleting all records from one title query cluster, without backfilling.
 influence={}
 for q in sorted({e['query']for e in rows}):
  influence[q]={a:sum(e['query']==q and a in e['selected'] and e['primary']=='1' for e in rows)for a in 'KSR'}
  influence[q]['gains']=[e['id']for e in rows if e['query']==q and e['secondary']=='1']
 print(pop,bounds,influence);print({a:len(v['positive_only'])for a,v in reviews.items()})
 dump(r/'identification.json',dict(phase_counts=pop,primary_bounds=bounds,expected_diff=str(expected),by_method=reviews,by_query=influence))
if __name__=='__main__':run()
