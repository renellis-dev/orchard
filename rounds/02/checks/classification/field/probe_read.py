"""Independent reading of the new cohort in J alias order. Does not open rankings.
Replaces timeouts only in a separate local reading table. M/Q reasons are linked
to the same article IDs in both views. No downloads and no score-based exclusions.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from common import *
from field_scope import parse_jats
from screen import brief_table,recover,normalize,ka,target,numeral
A=m/'transfer';B=r/'transfer'
pool={int(t['id'][1:]):t for t in load(B/'pool.json')}
def ident(i):return f'J{i:03}'
def orig(i):return A/(ident(i)+'.xml')
def ex(i):return A/'retry'/(ident(i)+'.xml')
def path(i):return orig(i)if orig(i).is_file()else ex(i)
def anno(i):return A/'annotate'/(ident(i)+'.json')
def doc(i):
    p=path(i)
    if not p.exists():return None
    q=anno(i)
    if q.exists():return load(q)
    d=recover(p,parse_jats(p))
    if d:dump(q,d)
    return d
def summary(i):
    d=doc(i)
    return ' '.join(normalize(d[j])for j in ('title','abstract','body'))
def sub(i,j):return doc(i)['tables'][j-1]
def tab(i,j,n=99,nchar=220):
    t=sub(i,j)
    print(i,j,t['label'],t['caption'][:250])
    for k,row in enumerate(t['rows'][:n]):print(k,'|'.join(row)[:nchar])
    if t['foot']:print(t['foot'][:250])
def tabs(*pairs):
    for x in pairs:tab(*x)
def clips(i,pat='overall|accura|accuracy|kappa|κ|confusion',b=55,a=98,n=7):
    s=summary(i);start=0;lst=[]
    for u in re.finditer(pat,s,re.I):
        if u.start()<start:continue
        start=u.end()+a
        lst.append(s[max(0,u.start()-b):start])
        if len(lst)>=n:break
    print(i,pool[i]['doi'],' / '.join(lst))
def name(i):
    return pool[i]['name'].replace('\n',' ')
def show(i,cap=42,first=54,full=False):
    d=doc(i)
    if not d:print(i,'no text',name(i)[:first]);return
    tables=[]
    for j,t in enumerate(d['tables'],1):
        u=brief_table(t)
        allx=normalize(' '.join(' '.join(v)for v in t['rows']))
        loose=sum(len(re.findall(r'(?<![\d.])\d+(?![\d.])',normalize(' '.join(v))))>=2 for v in t['rows'])>=2
        keep='I' in u['sig']or loose or re.search(r'confus|contingen|classification|overall|accura|kappa|predicted|reference\s+data|κ|matri[xc]|err(or|our) mat',u['caption']+' '+allx,re.I)
        if full or keep:tables.append(f"{j}{u['sig']}{u['n']}x{u['l']} "+u['caption'][:cap])
    print(str(i)+('+' if not orig(i).is_file()else ''),str(len(d['tables']))+'t',name(i)[:first],'; '.join(tables))
def group(i,j,*args):
    for x in range(i,j+1):show(x,*args)
if __name__=='__main__':
    group(*map(int,sys.argv[1:]))
