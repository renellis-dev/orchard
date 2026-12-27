/* SPDX-License-Identifier: MIT */
'use strict';
const $=id=>document.getElementById(id),seq=(n,fn)=>Array.from({length:n},(_,i)=>fn(i)),join=a=>a.join(''),num=v=>v.toLocaleString('en-US'),avg=a=>a.reduce((x,y)=>x+y,0)/a.length,sd=a=>Math.sqrt(avg(a.map(x=>(x-avg(a))**2)));
const select=(id,label,list)=>`<label>${label}<select id="${id}">${join(list.map(([key,x])=>`<option value="${key}">${x}</option>`))}</select></label>`;
const action=(id,msg,primary=false)=>`<button type="button" id="${id}" class="${primary?'primary':''}">${msg}</button>`;
const slider=(id,label,lo,hi,n)=>`<label class="ctrl">${label}<input type="range" min="${lo}" max="${hi}" id="${id}" value="${n}"><output id="${id}v" for="${id}">${n}</output></label>`;
function lab(n,title,why,bar,detail=''){
 const w=$('lab'+n);
 w.innerHTML=`<h2>${title}</h2><p class="explain">${why}</p><div class="tools">${bar}</div>${detail}<div class="result" aria-live="polite" id="r${n}"></div>`;
 return $('r'+n);
}
function bind(ids,fn){for(let id of ids){let input=$(id);input.addEventListener('input',()=>{if($(id+'v'))$(id+'v').value=input.value;fn()})}fn()}
function metric(arr){return '<div class="metrics">'+join(arr.map(([txt,x])=>`<span>${txt}　<b>${x}</b></span>`))+'</div>'}
const labs={};
labs['01']=()=>{
 const sets=[];for(let i=1;i<5;i++)for(let j=i+1;j<6;j++)for(let k=j+1;k<=6;k++)sets.push(''+i+j+k);
 const D=notebook.quant;
 const missing=k=>D.missing.filter(t=>t[0]===k).length;
 const out=lab('01','核对任意三列的覆盖','下面是三列应有的 27 种读数。暖色标记缺失项，括号里是该读数出现的次数。',select('col','选择列',sets.map(k=>[k,k.split('').join('、')+' 列 · 缺 '+missing(k)+' 项']))+action('gap','下一处缺口'),'<div class="arrays" id="twoSets"></div>');
 function show(){
  const v=$('col').value, view=(s,name)=>{
    let a=seq(27,i=>i.toString(3).padStart(3,'0')),b=a.map(u=>s.filter(w=>[...v].map(j=>w[+j-1]).join('')===u).length);
    return `<div><strong class="tilespan">${name}　${b.filter(Boolean).length} / 27</strong><div class="array" style="grid-template-columns:repeat(3,1fr)">${join(a.map((u,i)=>`<div class="tile ${b[i]?'':'lost'}">${u} (${b[i]})</div>`))}</div></div>`;
  };
  $('twoSets').innerHTML=view(D.printed[0],'印刷表')+view(D.repaired[0],'换两行后');
  const lost=D.missing.filter(x=>x[0]===v).map(x=>x[1]);
  out.innerHTML=lost.length?`第 ${[...v].join('、')} 列原来缺 <b>${lost.join('、')}</b>。换行后全部补齐。`:'这三列原本已经齐全，换行后仍然齐全。';
 }
 $('gap').onclick=()=>{do{$('col').selectedIndex=($('col').selectedIndex+1)%20}while(!missing($('col').value));show()};
 bind(['col'],show)
};
labs['02']=()=>{
 const D=notebook.league;
 const out=lab('02','比较八支队伍的合计行程','切换赛表和矩阵。横条从零起算，同一单位下使用相同刻度。',select('plan','赛表',[['A','A · 里程最均衡'],['B','B · 禁止同主场连打'],['C','C · 禁全部连打'],['D','D · 原表时间均等'],['E','E · 修正时间均等'],['VI','VI · 论文里程优化'],['IV','IV · 原联赛']])+select('unit','指标',[['km10','公里'],['t227','分钟 · 227'],['t217','分钟 · 217']]),'<div id="scores"></div><div class="hbars" id="bars"></div>');
 function show(){
  const tag=$('plan').value,x=D.values[tag],key=$('unit').value,km=key==='km10',v=x[key].map(u=>u/(km?10:1)),unit=km?' 公里':' 分钟';
  $('scores').innerHTML=metric([['均值',+avg(v).toFixed(4)],['标准差',sd(v).toFixed(4)],['最大差',+(Math.max(...v)-Math.min(...v)).toFixed(2)]]);
  $('bars').innerHTML=join(v.map((u,i)=>`<div class="bar"><span>${D.teams[i]}</span><div class="rail"><i style="width:${u/(km?100:80)}%"></i></div><span>${u.toFixed(km?1:0)}</span></div>`));
  out.innerHTML=`${sd(v)<1e-8?'<b>八队完全相等。</b> ':''}单位为${unit}。同主场连续交手 ${x.adjacent[0]} 次，互换主场连续交手 ${x.adjacent[1]} 次。${key==='t217'?'217 是由合计反推的候选修正。':''}`;
 }
 bind(['plan','unit'],show)
};
function decode64(x){let s=atob(x);return Uint8Array.from(s,a=>a.charCodeAt(0))}
labs['03']=()=>{
 const F=notebook.magic,base=decode64(F.boards),N=154656,w=new Uint8Array(N*63);
 let h=0;
 for(let t=0;t<base.length;t+=63)for(const p of F.trans)for(let mask=0;mask<8;mask++){
  for(let j=0;j<63;j++)w[h+j]=base[t+p[j]];
  F.twins.forEach(([j,k],i)=>{if(mask>>i&1){let z=w[h+j];w[h+j]=w[h+k];w[h+k]=z}});
  h+=63
 }
 if(h!==w.length)throw Error('六阶图集长度不符');
 const out=lab('03','试一张必须看五格的幻图','每一步只读一格。前 3 格固定，随后根据剩余候选选择。浅色数字是辨认结束后推回的格子。',action('reveal','揭开第 1 格',true)+action('difficult','五格难例')+action('any','随机换图')+select('policy','策略',[['flex','自适应'],['fixed','预定八格']]),'<div class="puz"><div id="tri"></div><div class="trace" id="trace"></div></div>');
 let secret=F.hard,candidates,asked,history;
 function split(C,j){let out=new Map();for(const off of C){let v=w[off+j];if(!out.has(v))out.set(v,[]);out.get(v).push(off)}return [...out.values()]}
 function direct(C){if(C.length<2)return 0;for(let j=0;j<63;j++)if(new Set(C.map(o=>w[o+j])).size===C.length)return j;return -1}
 function pick(){
  if(candidates.length<=1)return -1;
  if(asked.length<3||$('policy').value==='fixed')return F.fixed[asked.length];
  let a=direct(candidates);if(a>=0)return a;
  for(let j=0;j<63;j++)if(split(candidates,j).every(q=>direct(q)>=0))return j;
  throw Error('未找到两步辨认路径')
 }
 function draw(){
  let next=pick(),done=candidates.length===1;
  let dots=F.coords.map(([a,b,c],j)=>{let used=asked.includes(j),future=j===next,f=used?'#215e49':future?'#b0542f':done?'#d8e8d1':'#e1e7d8',x=174+(b-c)*14,y=17+(11-a)*24.25;
   return `<g><circle cx="${x}" cy="${y}" r="12.7" fill="${f}"/><text x="${x}" y="${y+4.7}" text-anchor="middle" fill="${used||future?'white':'#365a46'}" font-family="Consolas,monospace" font-size="13.5">${used||done?secret[j]:future?'?':''}</text></g>`});
  $('tri').innerHTML=`<svg class="diagram" role="img" aria-label="幻图，已揭开 ${asked.length} 格" viewBox="0 0 348 303">${join(dots)}</svg>`;
  $('trace').innerHTML=`剩余候选<br><strong id="ncand">${num(candidates.length)}</strong> 张<ol>${join(history.map(t=>'<li>'+t+'</li>'))}</ol><span class="sub">${done?'已唯一确定':`下一格　(${F.coords[next].join(',')})`}</span>`;
  $('reveal').disabled=done;$('reveal').textContent=done?'已辨认':'揭开第 '+(asked.length+1)+' 格';
  out.innerHTML=done?`只读了 <b>${asked.length} 格</b>。把留下的这张图与隐藏图逐格比较，${secret.every((v,j)=>v===w[candidates[0]+j])?'63 个位置全部相同。':'发生不符。'}`:'橙色问号标出下一格。按正文坐标读位置。候选数来自完整图集上的实时筛选。';
  $('reveal').onclick=()=>{if(done)return;candidates=candidates.filter(x=>w[x+next]===secret[next]);asked.push(next);history.push(`读到 ${secret[next]}　→　${num(candidates.length)} 张`);draw()};
 }
 function reset(s){secret=s;asked=[];history=[];candidates=seq(N,i=>63*i);draw()}
 $('any').onclick=()=>{let i=63*Math.floor(Math.random()*N);reset([...w.slice(i,i+63)])};
 $('difficult').onclick=()=>reset(F.hard);$('policy').onchange=()=>reset(secret);reset(secret)
};
labs['04']=()=>{
 const out=lab('04','比较保证成立的两端','维数 n 至少为 80。横条依次表示仍需 n−1 轮、尚未确定、至多 n−2 轮。只画到大端界的 1.15 倍。',slider('dim','维数 n',80,480,100),'<div id="ends"></div>');
 bind(['dim'],()=>{
   let n=+$('dim').value,L=(n-16)*(n-17)/2,U=n*(n-1)/2+9*n;
   $('ends').innerHTML=metric([['下端',num(L)],['主项',num(n*n/2)],['上端',num(U)]])+`<div class="ruler"><i style="flex:${L}"></i><i style="flex:${U-L}"></i><i style="flex:${.15*U}"></i></div>`;
   out.innerHTML=`每轮揭示 2 到 <b>${num(L)}</b> 点时，恰需 ${n-1} 轮。从 <b>${num(U)}</b> 点起，至多 ${n-2} 轮。精确阈值还在 (${num(L)}, ${num(U)}] 内。`;
 })
};
labs['05']=()=>{
 const out=lab('05','检查一个边长是否恰好达到上界','下面按整数公式计算。可直接输入 2 到 1,000,000 的整数，或跳到下一个命中。','<label>边长 n <input id="length" type="number" min="2" max="1000000" step="1" value="24"></label>'+action('hit','下一个命中')+action('miss','看 n = 25'),'<div id="polygon"></div>');
 const calc=n=>{
  let a=Math.floor(Math.sqrt(3*n*n));while((a+1)**2<=3*n*n)a++;while(a*a>3*n*n)a--;
  const T=x=>{let g=(3*n-x)*[0,1,2,1][(x-n)%4];return Math.max(g,(3*Math.abs(x*x-3*n*n)+g)/2)};
  let W=2*a+1,b=T(a),c=T(a+1);
  return {a,W,b,c,d:n<4?b:Math.min(W,b,c)}
 };
 function show(){
  let v=+$('length').value;if(!Number.isInteger(v)||v<2||v>1000000){$('polygon').innerHTML='';out.textContent='请输入 2 到 1,000,000 的整数。';return}
  let {a,W,b,c,d}=calc(v);
  $('polygon').innerHTML=metric([['a',num(a)],['上界 W',num(W)],['T(a)',num(b)],['T(a+1)',v>=4?num(c):'另列'],['D₃',num(d)]]);
  out.innerHTML=`<b>${d===W?'取到上界':'未取到上界'}</b>。最优偏差与上界相差 ${num(W-d)}。${v<4?'此处用小边长公式。':'前一百万以内共命中 16,345 次。'}`;
 }
 $('hit').onclick=()=>{let a=Math.floor(Number($('length').value));if(a<2||a>=1e6)a=1;do{a++;if(a>1e6)a=2;let z=calc(a);if(z.d===z.W)break}while(true);$('length').value=a;show()};
 $('miss').onclick=()=>{$('length').value=25;show()};bind(['length'],show)
};
labs['06']=()=>{
 const D=notebook.cell;
 const out=lab('06','删除一组基后，能否同时赋值？','拖动滑块选择删除哪一组。每个方块显示该组基中赋为 1 的射线条数。点方块可查看对应的四条射线。',slider('erased','删除第几组',1,147,1),'<div id="votes" class="votes"></div><div id="basisrow" class="sub"></div>');
 function show(){
  const i=+$('erased').value-1,ones=new Set(D.removals[i]);
  const counts=D.bases.map(row=>row.filter(x=>ones.has(x)).length);
  function inspect(j){
   $('votes').querySelectorAll('button').forEach((b,k)=>b.classList.toggle('sel',j===k));
   $('basisrow').textContent='第 '+(j+1)+' 组　'+D.bases[j].map(x=>'射线 '+x+' → '+Number(ones.has(x))).join('， ')
  }
  $('votes').innerHTML=join(counts.map((v,j)=>`<button type="button" class="${i===j?'skip':''}" aria-label="第 ${j+1} 组，${v} 条为 1">${v}</button>`));
  [...$('votes').children].forEach((b,j)=>b.onclick=()=>inspect(j));
  inspect(i);out.innerHTML=`选 ${ones.size} 条射线赋值为 1，保留的 <b>${counts.filter((c,j)=>c===1&&j!==i).length} / 146</b> 组满足条件。暖色方块是删除的组。`
 }
 bind(['erased'],show)
};
labs['07']=()=>{
 const lengths=[4,6,8,10,12,14,16].map(x=>[x,x]);
 const out=lab('07','检查棋盘布点能否合成指定位置','选偶数边长，再移动目标和的两个坐标。深色圆点是传感器，暖色圆圈是其中一组加数。',select('sideX','X',lengths)+select('sideY','Y',lengths),'<div class="tools">'+slider('sumX','横坐标',0,12,5)+slider('sumY','纵坐标',0,12,7)+'</div><div id="layout07"></div>');
 $('sideX').value='6';$('sideY').value='6';
 function show(){
  const X=+$('sideX').value,Y=+$('sideY').value;
  for(let [key,x]of [['sumX',X],['sumY',Y]]){$(key).max=2*x;$(key+'v').value=$(key).value}
  const u=+$('sumX').value,v=+$('sumY').value;
  let pts=[];for(let j=0;j<=Y;j++)for(let i=0;i<=X;i++)if((i+j)%2||(i===0||i===X)&&(j===0||j===Y))pts.push([i,j]);
  let pairs=[],numNear=0,sums=new Set();
  pts.forEach(([i,j],a)=>pts.slice(a).forEach(([x,y])=>{if(Math.abs(i-x)+Math.abs(j-y)===1)numNear++;if(i+x===u&&j+y===v)pairs.push([[i,j],[x,y]]);sums.add((i+x)+','+(j+y))}));
  let pair=pairs[0],dots=[];for(let j=0;j<=Y;j++)for(let i=0;i<=X;i++){
   let inc=pts.some(([x,y])=>i===x&&j===y),sel=pair.some(([x,y])=>i===x&&j===y);
   dots.push(`<circle cx="${22+i*28}" cy="${22+(Y-j)*28}" r="${sel?10:inc?7:2}" fill="${sel?'#b75025':inc?'#27604a':'#c1d0bc'}"/>`)
  }
  $('layout07').innerHTML=`<svg class="diagram" role="img" aria-label="传感器位置，原点在左下" viewBox="0 0 ${44+X*28} ${44+Y*28}">${join(dots)}</svg>`+metric([['传感器数',pts.length],['相邻对数',numNear],['不同的和',sums.size+'/'+((2*X+1)*(2*Y+1))]]);
  out.innerHTML=`<b>(${u},${v}) = (${pair[0]}) + (${pair[1]})</b>。共有 ${pairs.length} 种无序表示，允许同一点用两次。原点在左下。`;
 }
 bind(['sideX','sideY','sumX','sumY'],show)
};
labs['08']=()=>{
 const D=notebook.cube,keys=a=>new Set(a.map(p=>p.join(''))),old=keys(D.base),cut=keys(D.remove),put=keys(D.insert);
 const out=lab('08','把 8 个点换成 9 个，会发生什么？','每块是固定 z 的切片，列为 x，行为 y。切换到试换方案，逐条查看红框里的违规直线。',select('swap','点集',[['new','试换后的 75 点'],['base','原来的 74 点']])+select('line08','直线',D.bad.map((p,i)=>[i,'第 '+(i+1)+' 条'])), '<div class="cubes" id="slices"></div>');
 bind(['swap','line08'],()=>{
  const test=$('swap').value==='new',line=D.bad[+$('line08').value],bad=keys(line);
  $('line08').disabled=!test;
  $('slices').innerHTML=join(seq(7,z=>`<div class="slice" style="grid-template-columns:repeat(7,1fr)"><strong>z = ${z}</strong>${join(seq(49,k=>{let s=''+k%7+Math.floor(k/7)+z;let t=test&&put.has(s)?'new':test&&cut.has(s)?'cut':old.has(s)?'occupied':'',u=test&&bad.has(s);
    return `<i class="${t}${u?' err':''}" title="${s}">${t==='cut'?'×':t==='new'?'+':t?'•':''}</i>`
  }))}</div>`));
  out.innerHTML=test?`<b>${line.map(p=>'('+p+')').join('、')}</b> 共线。× 表示拿掉，+ 表示补入。另有 15 条违规直线。`:'原解有 74 点。4,429 条至少穿过三个格点的极大直线中，没有一条被它占三次。'
 })
};
labs['09']=()=>{
 const D=notebook.torus,palette=['#185746','#e2b85c','#87b8a4','#9b3e28','#455e92','#ecd9bb','#835885'];
 const out=lab('09','看六色周期何时闭合','每个小矩阵是一层。行、列和层都首尾相接，数字同时标出颜色。滑动查看不同长度和接缝。',slider('ring','层数 n',3,60,6)+action('nextLayer','向前一层')+action('seam','看接缝'),'<div class="tori" id="ringFig"></div>');
 let start=0;
 function show(){
  let n=+$('ring').value,words=[];
  if(n%6===0)words=seq(n,i=>D.six[0][i%6]);
  else if(n===3||n===4)words=D.seven[n];
  else{let k=[5,7,8,9,11].find(x=>x%5===n%5);words=[...D.seven[k]];for(let i=k;i<n;i+=5)words.push(...D.seven[5])}
  const at=(i,j,z)=>words[(z+n)%n][((i+3)%3)*4+(j+4)%4];
  const around=([i,j,z])=>[[i-1,j,z],[i+1,j,z],[i,j-1,z],[i,j+1,z],[i,j,z-1],[i,j,z+1]];
  let issues=0;
  for(let z=0;z<n;z++)for(let i=0;i<3;i++)for(let j=0;j<4;j++){
   const v=[i,j,z],C=at(...v),ns=around(v);
   for(let u of ns){let c=at(...u);if(c===C||ns.filter(t=>at(...t)===c).length>1&&around(u).filter(t=>at(...t)===C).length>1)issues++}
  }
  const cap=new Set(words.join('')).size;
  $('ringFig').innerHTML=join(seq(Math.min(n,6),index=>{
    let z=(start+index)%n;
    return `<div class="slice" style="grid-template-columns:repeat(4,1fr)"><strong>第 ${z+1} 层</strong>${join([...words[z]].map(c=>`<i style="background:${palette[c]};color:${[1,2,5].includes(+c)?'#142b23':'white'}">${c}</i>`))}</div>`
  }));
  out.innerHTML=`全图 <b>${12*n} 个点，${cap} 色</b>。${issues?'检查失败。':'相邻异色，逐边检查没有双色四点路径。'}${n%6?'六色周期无法在这一长度闭合。':'每六层重复一次。'}`
 }
 $('ring').oninput=()=>{start=0;$('ringv').value=$('ring').value;show()};
 $('nextLayer').onclick=()=>{start=(start+1)%Number($('ring').value);show()};$('seam').onclick=()=>{start=Number($('ring').value)-3;show()};show()
};
labs['10']=()=>{
 const data=notebook.tokens;
 const families=[...data.p.map(a=>[...a,9,10]),...data.f.map(a=>[...a,9]),...data.w.map(a=>[...a,10]),...data.q];
 const names=['0','1','2','3','4','5','6','7','8','a','b'],fmt=u=>u.map(i=>names[i]).join(' ');
 const boards=[];function add(a,k){if(a.length===4){boards.push(a);return}for(let i=k;i<11;i++)add([...a,i],i+1)}add([],0);
 function reachable(a,b){let c=a.filter(i=>!b.includes(i)),d=b.filter(i=>!a.includes(i));return c.length===0||c.length===1&&(c[0]>=9)!==(d[0]>=9)}
 const links=boards.map(v=>families.filter(u=>reachable(v,u)));
 let selected=new Set(boards[0]);
 const out=lab('10','任挑一种摆法，看看谁能覆盖它','大侧有 0 到 8，小侧有 a 和 b。点击已选位置拿起棋子，再选一个空位。每次只能跨侧移动一枚。',action('single','只覆盖一次的例子')+action('many','覆盖五次的例子')+action('random10','换一组'),'<div class="tokens" id="pick10"></div><div class="steps" id="options10"></div>');
 $('pick10').innerHTML=join(names.map((v,i)=>`<button type="button" id="token${i}" aria-label="${i<9?'大侧':'小侧'} ${v}"${i===9?' style="margin-left:10px"':''}>${v}</button>`));
 function show(){
  let a=[...selected].sort((x,y)=>x-y);
  names.forEach((v,i)=>{let b=$('token'+i);b.setAttribute('aria-pressed',selected.has(i)?'true':'false')});
  if(a.length<4){out.textContent='还要选 '+(4-a.length)+' 个位置。';$('options10').innerHTML='';return}
  let index=boards.findIndex(v=>v.every(i=>selected.has(i))),hits=links[index];
  $('options10').innerHTML=join(hits.map(v=>{
    let q=a.filter(x=>!v.includes(x)),w=v.filter(x=>!selected.has(x));
    return `<span>${fmt(v)}　·　${q.length?names[q[0]]+' → '+names[w[0]]:'本身入选'}</span>`
  }));
  out.innerHTML=`摆法 <b>${fmt(a)}</b> 可由 ${hits.length} 个已选状态覆盖。直接重算全部 ${boards.length} 种摆法，其中 <b>${links.filter(x=>!x.length).length}</b> 种没有覆盖。`;
 }
 names.forEach((v,i)=>$('token'+i).onclick=()=>{if(selected.has(i))selected.delete(i);else if(selected.size<4)selected.add(i);else{out.textContent='已放满四枚。先点一个已选位置，再换到新的空位。';return}show()});
 function choose(i){selected=new Set(boards[i]);show()}
 $('single').onclick=()=>choose(links.findIndex(v=>v.length===1));$('many').onclick=()=>choose(links.findIndex(v=>v.length===5));$('random10').onclick=()=>choose(Math.floor(Math.random()*330));show()
};
const init=new Set();
function showPage(){
 const requested=location.hash.slice(1),id=$('p'+requested)?.matches('main article')?requested:'README';
 document.querySelectorAll('main article').forEach(node=>node.hidden=node.id!=='p'+id);
 for(let a of document.querySelectorAll('[data-page]')){
   let v=a.dataset.page===(id==='04-linear'?'04':id);
   a.classList.toggle('active',v);
   if(v)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current')
 }
 $('jump').value=id;
 document.title=$('p'+id).querySelector('h1').textContent+' · 果园第三轮';
 if(!init.has(id)&&labs[id]){labs[id]();init.add(id)}
 if(id==='replay'&&!$('inlineCode')){
  const host=$('preplay').querySelector('.notes');
  const panel=document.createElement('details');panel.id='inlineCode';
  panel.innerHTML='<summary>单独保存复核文件</summary><p>完整运行建议下载果园仓库。单独保存时，请在 rounds/03 下保留所示的相对目录。</p>'+join(Object.keys(localFiles).sort().map(p=>`<a data-source="${p}" href="${p}" download="${p.split('/').pop()}">${p} ↓</a>　`));host.append(panel);
 }
 window.scrollTo(0,0)
}
document.addEventListener('click',e=>{
 let a=e.target.closest('a[data-source]');if(!a)return;
 let file=localFiles[a.dataset.source];if(!file)return;
 e.preventDefault();const b=document.createElement('a');
 let url=URL.createObjectURL(new Blob([decode64(file)],{type:'application/octet-stream'}));b.href=url;b.download=a.download;document.body.append(b);b.click();b.remove();setTimeout(()=>URL.revokeObjectURL(url),5000)
});
$('jump').onchange=()=>location.hash=$('jump').value;
$('print').onclick=()=>window.print();
window.addEventListener('hashchange',()=>{showPage();$('main').focus({preventScroll:true})});showPage();
