"""Exhaustive independent tests of max chance under joint perturbations.
All nonnegative K by K integer tables for the specified N, not random draws.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import itertools,math
from collections import defaultdict
from concentration import cap,extremal,calc
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import r,dump

def check(k,n):
    # Class relabelling lets us retain sorted starting references. The
    # perturbed reference is deliberately UNSORTED during the test.
    best=defaultdict(int)
    hist=set()
    count=0
    for q in itertools.combinations_with_replacement(range(k*k),n):
        row=[0]*k;col=[0]*k
        e=0
        for v in q:
            i,j=divmod(v,k);row[i]+=1;col[j]+=1;e+=i!=j
        hist.add(tuple(sorted(row,reverse=True)))
        key=(tuple(row),e)
        val=sum(y*z for y,z in zip(row,col))
        best[key]=max(best[key],val)
        count+=1
    assert count==math.comb(n+k*k-1,n)
    cases=0
    for x in sorted(hist):
        mx=[[-1]*(n+1) for _ in range(n+1)]
        for (a,e),v in best.items():
            t=sum(max(0,s-u) for s,u in zip(a,x))
            mx[t][e]=max(mx[t][e],v)
        for t in range(n+1):
            for e in range(n+1):
                mx[t][e]=max(mx[t][e],mx[t-1][e]if t else -1,mx[t][e-1]if e else -1)
                assert mx[t][e]==cap(x,t,e)==calc(extremal(x,t,e))[2]
                cases+=1
    return [k,n,count,len(hist),cases]

def run():
    tests=[check(k,n)for k,h in [(2,24),(3,12),(4,6),(5,4)]for n in range(1,h+1)]
    return dict(tables=sum(t[2]for t in tests),queries=sum(t[-1]for t in tests),tests=tests)

if __name__=='__main__':
    t=run()
    print('tables',t['tables'],'queries',t['queries'])
    dump(r/'field/concentration_test.json',t)
