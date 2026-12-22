"""One new proposal, trained ONLY on L001...L426: can internal arithmetic
signals order the queue? No gold judgments or file access in a ranker.
The outputs are hints for human reading, never conclusions about a source.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
import re
from field_scope import rankit,plain
from bounds import F,calc,cell,box

def num(s):
    v=plain(s).strip().replace(',','').replace(' ','')
    if re.fullmatch(r'\d{1,9}(?:\.0+)?',v):return int(v.split('.')[0])
    return None

def blocks(t):
    # choose one informative block in each table; this favours the
    # largest diagonally concentrated square with consistent row endings.
    h=[[num(v)for v in row]for row in t['rows']]
    def windows():
        for a in range(min(len(h),22)):
            for b in range(1,min(len(h[a]),5)):
                for c in [b,b-1]:
                    x=[]
                    for i in range(1, min(20,len(h)-a)+1):
                        start=[b]+[c]*(i-1)
                        x=[u[j:j+i]for j,u in zip(start,h[a:a+i])]
                        if any(len(u)<i or None in u for u in x):break
                        if i<2:continue
                        diag=[x[u][u]for u in range(i)]
                        n=sum(map(sum,x));d=sum(diag)
                        if n<10 or d*2<n or sum(v>0 for v in diag)<max(2,i-1):continue
                        def get(t,j):return t[j]if len(t)>j else None
                        end=[get(y,j+i)for j,y in zip(start,h[a:a+i])]
                        row=[sum(u)for u in x]
                        col=list(map(sum,zip(*x)))
                        cm=[]
                        if a+i<len(h):
                            z=h[a+i]
                            cm=max(([get(z,j+l)for j in range(i)]for l in range(1,4)),
                                   key=lambda t:sum(v==w for v,w in zip(t,col)))
                        def matches(s,t):return sum(v==w for v,w in zip(s,t))
                        fit=matches(end,row)+matches(cm,col)
                        yield (6*i+3*fit+2*(d*5>=n*4),i,F(d,n),-a,-b,-c),x,end,cm
    return max(windows(),default=None,key=lambda z:z[0])

def tokens(s,pat):
    for x in re.finditer(pat+r'[^\d]{0,22}((?:0?\.\d+|\d+(?:\.\d+)?)(?:\s*%)?)',s):
        v=x[1].replace(' ','')
        if '%'not in v and F(v)>1:
            if '.'not in v:continue
            v+='%'
        lo,hi=cell(v)
        if lo>0 and hi<=1:yield v

def detect(t):
    s=plain(' '.join([t['caption']]+[' '.join(v)for v in t['rows']]+[t['foot']]))
    v=blocks(t)
    if not v:return [0]
    z,x,end,cm=v
    n,d,_,p,k=calc(x)
    if k is None:return [0]
    K=len(x)
    pp=list(tokens(s,r'(?:overall\s*(?:classification\s+)?accura\w*|\bo\.?a\.?\b)'))
    kk=list(tokens(s,r'(?:kappa|κ)'))
    def off(u,f):
        a,b=cell(u)
        return abs((a+b)/2-f)>max(F(1,100),(b-a)/2)
    conflict=int(bool(pp and kk and len(pp)==len(kk)==1 and not box(K,*cell(pp[0]),*cell(kk[0]))))
    met=int(bool(pp) and all(off(y,p)for y in pp))+int(bool(kk)and all(off(y,k)for y in kk))
    def bad(a,b):
        diff=[abs(t-u)for t,u in zip(a,b)if u is not None]
        return int(len(diff)==K and diff.count(0)>=max(1,K-2) and max(diff)>0)
    marg=bad(list(map(sum,x)),end)+bad(list(map(sum,zip(*x))),cm)
    point=bool(re.search(r'confus|(?:error|accurac\w*|classif\w*|validation) (?:matri|table)|ground truth|reference data|omission|producer|(?:\bua\b|\bpa\b)',s))
    # Multiple periods or incomplete cells often cause wrong matchings.
    # Suppress a signal rather than infer labels.
    if len(pp)>1 or len(kk)>1:met=0
    value=(8*conflict+4*met+2*marg) if (point or pp or kk) and (K>=3 or point) else 0
    return [value,K,conflict,met,marg,int(point),n,d,pp,kk]

def indicators(d):
    if not d:return dict(T=-1,S=-1,G=-1,W=-1,A=-1,signals=[])
    t,s=rankit(d)
    g=rankit(dict(title='',abstract='',body='',refs='',tables=[dict(caption='',rows=v['rows'])for v in d['tables']]))[1]
    v=plain(d['body'])
    w=len(re.findall(r'(?:confusion|error) matri',v))
    a=[detect(tab)for tab in d['tables']]
    warn=0
    for tab in d['tables']:
        rows=tab['rows']
        for rr in rows[:5]:
            if not any('kappa' in plain(v)for v in rr):continue
            pairs=[j for j in range(len(rr)-1)if 'overall accura'in plain(rr[j]) and 'kappa'in plain(rr[j+1])]
            for t0 in rows[rows.index(rr)+1:]:
                if len(t0)!=len(rr):continue
                for j in pairs:
                    u=t0[j];v=t0[j+1]
                    if not all(re.fullmatch(r'[0-9]*[.][0-9]+%?',y)for y in [u,v]):continue
                    def prop(z):return z if '%'in z or F(z)<=1 else z+'%'
                    if cell(prop(v))[0]>cell(prop(u))[1] and cell(prop(v))[0]<=1:warn=12
    alert=max([item[0]for item in a]+[warn]) if (s>=13 and g>=5) else 0
    return dict(T=t,S=s,G=g,W=w,A=alert*100+s,signals=a,warn=warn)

def ranking(items,values):
    """Reuse the exact tie function of the first study."""
    from field_scope import h
    out={z['id']:{}for z in items}
    for g in sorted({z['period']for z in items}):
        q=[z for z in items if z['period']==g]
        for arm in 'TSGWA':
            for i,z in enumerate(sorted(q,key=lambda t:(-values[t['id']][arm],h('ties',t['doi']))),1):
                out[z['id']][arm]=i
    return out
