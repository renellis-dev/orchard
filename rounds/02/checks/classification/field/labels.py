from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from screen import *
extra={int(t.split()[0].rstrip('?!')):t for t in read(B/'kappa.txt').splitlines()}
Mdata={int(t['id'][1:]):t for t in load(B/'matrix.json')}
auto={n:t['printed_k']for n,t in Mdata.items() if t['printed_k']!='-'}
done=set(auto)|set(extra)

def build():
 D={int(t.split()[0]):t.split(maxsplit=1)[1]for t in read(B/'exclusions.txt').splitlines()}
 assert set(D).isdisjoint(Mdata)
 out=[];items=load(B/'population.json');probe=load(B/'blind.json')
 for i,u in enumerate(items,1):
  k=u['id'];assert i==int(k[1:])
  ed=extra.get(i,'').split(maxsplit=1)
  val=None if i==176 else int(i in Mdata)
  if i==176:note='无正文';use=None
  elif i in auto:note='原表或对应正文 '+auto[i];use=1
  elif ed:note=ed[-1];use=0 if ed[0][-1]in '?!'else 1
  elif i in [80,141,162,179,255,265,372]:note='书目、人名或其他词';use=0
  else:note='未检出符合条件的数字';use=0
  if val:
   z=Mdata[i];reason=z['table']+' '+z['tag']
  elif i==176:reason='仅有题录，无正文'
  elif i in D:reason=D[i]
  elif not probe[k]['tab']:reason='无正文表'
  elif not any(x['ct']>=2 for x in probe[k]['tab']):reason='未定位到完整的整数计数表'
  else:reason='未确认同类目实图验证整数表与对应总体数值'
  out.append(dict(id=k,matrix=val,adopt=use,note=reason,evidence=note,uncertain=bool(ed and ed[0].endswith('?'))))
 return out
if __name__=='__main__':
 assert not(B/'labels.lock.json').exists()
 out=build();dump(B/'labels.json',out)
 d={'at':now(),'n':len(out),'matrix':sum(t['matrix']==1 for t in out),'numeric':sum(t['adopt']==1 for t in out),
  'files':{f:sha(B/f)for f in ['start.json','protocol.md','population.lock.json','retrieval.json','rank.lock.json','readnotes.md','blind.json','matrix.txt','exclusions.txt','kappa.txt','matrix.json','labels.json']},
  'code':{f:sha(w/f)for f in ['field_scope.py','field/screen.py','field/matrix.py','field/labels.py']}}
 dump(B/'labels.lock.json',d)
 print(d['at'],d['matrix'],d['numeric'],sha(B/'labels.json'))
