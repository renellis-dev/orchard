from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from screen import doc,A,B,sha,dump,load

def number(s):return int(s.replace(',',''))
def cells(row,k):return [number(x)for x in row[1:k+1]]
def digits(i,j):return doc(i)['tables'][j-1]['rows']

def extract():
    rec={}
    for j in range(6,10):
        rows=digits(396,j)
        h=digits(396,3)[2+j%2]
        off=2 if j<8 else 5
        assert cells(rows[8],7)==[0]*7
        rec['L396.%s'%j]=dict(x=[cells(u,7)for u in rows[1:8]],
             oa=h[off],k=h[off+1],row=[number(u[8])for u in rows[1:8]],col=cells(rows[9],7))
    rows=digits(311,2)
    for j in range(4):
        t=rows[8*j:8*j+8]
        rec['L311.'+t[0][0][-4:]]=dict(x=[cells(u,3)for u in t[2:5]],oa=t[6][3],k=t[7][3],
             row=[number(u[4])for u in t[2:5]],col=cells(t[5],3))
    for j in [260,47]:
        rows=digits(j,2 if j==260 else 5)
        for u in (range(1,5)if j==260 else range(1,11)):
            if j==260:
                lab=rows[1][u-1];p=rows[7][u];kap=rows[8][u].replace(" ","")
                entry=dict(ua=[t[u]for t in rows[2:7]],pa=[t[u+4]for t in rows[2:7]])
            else:
                lab,p,kap=rows[u][1:4];entry={}
            rec['L%03d.'%j+lab]=dict(oa=p+'%',k=kap,**entry)
    for a in load(B/'matrix.json'):
        if a['id'] not in ('L331','L287'):continue
        rec[a['id']]=dict(x=a['matrix'],oa=a['printed_oa'],k=a['printed_k'],
                 row=a['reported_rows'],col=a['reported_cols'])
    for i in [396,311,260,47,331,287]:
        print(i,sha(A/f'L{i:03}.xml'))
    dump(B/'examples.json',rec)

if __name__=='__main__':extract()
