#set document(title:"十顶点桥图的线图极值与张量指数", author:"Orchard contributors",keywords:("欧氏张量几何","图张量","托勒密不等式","三正则图","稳定性"))
#let ink=rgb("#152b40")
#let muted=rgb("#506476")
#let teal=rgb("#00685e")
#let haze=rgb("#eef6f4")
#let gold=rgb("#a0521b")
#let hair=rgb("#bccdd1")
#let sans=("Calibri","Microsoft YaHei")
#let oai="https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026"
#let tom="https://hexagonmath.org/pdf/2612.00226v8"
#let lep="https://hexagonmath.org/pdf/2612.02049v1"
#let bro="https://hexagonmath.org/pdf/2612.03183v1"
#let code="https://github.com/renellis-dev/orchard/blob/1c517d479d9ff7c24351ef95d952fb9bf1a1930e/cases/etg/"
#let src(name,body)=text(fill:teal,link(code+name,body))
#let urlto(url,body)=text(fill:teal,link(url,body))
#let small(body)=block(width:100%)[#set text(size:10.4pt);#set par(leading:0.68em);#body]
#let subline(t)=text(font:sans,size:9.9pt,fill:muted,t)
#let ref(url,loc,body)=text(fill:teal,link(url+"#page="+str(loc),body))
#set page(paper:"a4",margin:(x:20mm,top:22mm,bottom:22mm),
 header:context [
   #set text(font:sans,size:9pt,fill:muted)
   #text(fill:teal,weight:"bold")[欧氏张量几何] #h(7pt) / #h(7pt)十顶点桥图的线图极值与张量指数 #h(1fr) 2026.12.21
   #v(4pt)#line(length:100%,stroke:0.6pt+hair)
 ],
 footer:context [
   #line(length:100%,stroke:0.5pt+hair)
   #v(3pt)
   #set text(font:sans,fill:muted,size:8.7pt)
   #link("https://github.com/renellis-dev/orchard/tree/1c517d479d9ff7c24351ef95d952fb9bf1a1930e/cases/etg")[果园研究稿 · Orchard contributors]　/　#link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0]　/　未经同行评议 #h(1fr) #text(fill:ink,weight:"bold")[#counter(page).display("1")]　/　#counter(page).final().first()
 ])
#set text(font:("Libertinus Serif","Microsoft YaHei"),size:12.1pt,fill:ink,lang:"zh")
#set par(justify:true,leading:0.96em,spacing:1.28em)
#set math.equation(numbering:none)
#show math.equation: set block(above:1.22em,below:1.22em)
#show heading: set text(font:sans,weight:"bold",fill:ink)
#show heading.where(level:1):set text(size:19pt)
#show heading.where(level:2):set text(size:13pt,fill:teal)
#show heading.where(level:2):set block(above:1.5em,below:1.17em)
#show strong: set text(font:sans,weight:"bold")
#let eyebrow(t)=block(below:6pt,text(font:sans,fill:teal,size:9.6pt,weight:"bold",t))
#let fact(body)=block(width:100%,inset:(x:12pt,y:9pt),fill:haze,stroke:(left:2.2pt+teal),body)
#let th(..cells)=table.header(..cells.pos().map(x=>text(font:sans,weight:"bold",fill:teal,x)))
#set table(stroke:(x,y)=>(bottom:0.45pt+hair),inset:(x:5pt,y:6pt),fill:(_,y)=>if y==0 {haze},align:horizon)
#let foot(body)=block(text(font:sans,size:9.8pt,fill:muted,body))

#eyebrow[研究预印本　/　组合优化与张量渐近秩]
= 十顶点桥图的线图极值与张量指数

#subline[Orchard contributors　　2026 年 12 月 21 日　　#src("proof.md")[English manuscript]　·　#src("README.zh-CN.md")[证明与代码]]

从两个四面体的骨架出发，各在一条边上插入一个点，再把这两个新点连起来。得到的图 $X$ 有 10 个顶点，15 条边，中间那条边是一座桥。把每条边看成一个站点，共端点的两条边就要付一次它们之间的距离。固定距离的尺度后，这 30 笔费用加起来最多是多少？

#image("bridge.svg", width:100%,alt:"两份各细分一条边的四顶点完全图由桥 7 连接。圆、菱形、方形分别移到 A、B、C 三点。")
#foot[图 1　两侧各有 7 条内边，公用桥 7。数字标在原图的边上。形状表示一组取等方案，右侧展示这组方案用到的三个平面点。]

#fact[
*几何主定理*　对线图 $G=L(X)$，在第 2 页规定的归一化下，平面、CAT(0) 空间、托勒密伪度量三种范围的最大值都等于 *$64/3$*。保留站点标号，恰有 *100 个*最优距离矩阵。按线图的对称性归并，得到 *6 类*。
]

#ref(tom,50)[Tomar] 已给出 $64/3$ 的分组值。由 #ref(lep,4)[Lepiarz 的局部界] 得到上界 $107/5$。二者只差 $1/15$。我们的证明用三个整数证书覆盖半张图全部 28 个距离坐标，再由一条质量不等式唯一确定跨桥距离。

*更多份共点*　把图 1 的一侧复制 $m$ 次，并让所有副本共用 7 号站点。极值为 $32m/3$，最优矩阵恰有 $10^m$ 个。总分少 $Delta$ 时，所有距离与某一个最优矩阵的偏差都在 $256 sqrt(Delta)$ 之内。这个平方根次数不能提高。

*条件性张量推论*　在第 9 页列出的五项外部结果下，每条线维数为 $n>=2$ 的图张量渐近秩为 $n^(64 \/ 3)$。几何主定理及稳定性结论均不依赖这五项结果。

#foot[阅读顺序　问题与构造见第 2–3 页，连续上界见第 4–5 页，拼接和稳定性见第 6–8 页，张量应用见第 9 页，复算方法与文献见第 10–11 页。第 12–17 页附完整整数证书。]

#pagebreak()
#eyebrow[01　/　问题与归一化]
= 从原图的一条边到线图的一个站点

原图 $X$ 的每个顶点恰有三条边相接，对应线图中的一个三角形。不同顶点产生的三角形不共边，恰好分割线图的边集。按图 1 编号，每侧的五组三角形为
$ 345, quad 246, quad 125, quad 036, quad 017. $
例如 “345” 表示站点 3、4、5 两两相连。记这八站点、十五条边的图为 $H$。取 $m>=1$ 份 $H$，只将 7 号站点合为同一个点，记作 $G_m$。于是 $G_1=H$，$G_2=G$。此后不要求 $G_m$ 都来自三正则图。

== 为什么挑它
若 $X$ 能正确三边染色，那么在左侧五个顶点处，每色各出现五次。内边每条计两次，唯一的桥只能让一种颜色的次数变成奇数，矛盾。图 1 的每一侧把 0 号边改用第四种颜色，即得正确四色边染色。

这是 #ref(tom,50)[Tomar 第 50 页]明列的例子。他在#ref(tom,83)[第 83 页]指出，Petersen 图以外，尚不知任何第二类三正则图线图的精确张量指数。Petersen 图的几何极值由 #ref(bro,1)[Bronder] 求出。本稿处理上面的桥图。

== 允许哪些距离
在站点集上取实值伪度量 $d$。它对称、非负，对角为零，满足三角不等式。不同站点可以重合。再对任意四点与每组非负实质量 $w$ 要求
$ d_(a b) d_(c e) <= d_(a c) d_(b e) + d_(a e) d_(b c), $
$ Q_d (w) := (sum_i w_i)^2 - 4 sum_(i<j) w_i w_j d_(i j) >= 0. $
第一条是托勒密不等式。第二条等价于
$ C(d) := 4 max_(w>=0, sum_i w_i=1) sum_(i<j) w_i w_j d_(i j) <= 1. $
两点各放单位质量给出 $d_(i j)<=1$。把未用站点的质量补零可见，限制到子集仍可行。对任意图 $K$ 记边长之和为 $S_K (d)$，在上述约束下的最大值为 $kappa_P (K)$，再要求距离来自 CAT(0) 空间时记作 $kappa(K)$。

#fact[*包含关系*　平面是 CAT(0) 空间，CAT(0) 距离必满足托勒密不等式。因此只须在平面构造下界，再对全部可行伪度量证明同值的上界。]

#pagebreak()
#eyebrow[02　/　取等构造]
= 先用一个分组猜出三条边长

按图 1 把 0 至 7 号站点依次标成 #raw("AABBACCC")。让同类站点重合，设 $p=d(A,B)$，$q=d(A,C)$，$r=d(B,C)$。一侧 15 条边中，有一条类内边，三种跨类边分别有 4、6、4 条。因此
$ S_H=4p+6q+4r, quad Q_d (3,2,3)=64-6 S_H. $
这就给出该分组的上界 $32/3$。这里的三个数是放到三类上的总质量。若取等，三个质量都严格为正，任一方向都可作足够小的正负扰动。二次式在该点的一阶导数必须为零，即
$ 2p+3q=3p+3r=3q+2r=4. $
解得 $p=r=2/3$、$q=8/9$。可取平面坐标
$ A=(-4/9,0), quad B=(0,(2 sqrt(5))/9), quad C=(4/9,0). $
三类总质量任取 $a,b,c$ 时，直接展开得
$ 9 Q_d (a,b,c)=(-a+3b-c)^2+8(a-c)^2. $
所以所有质量约束都满足，且 $C(d)=1$。平面满足托勒密不等式。

== 十个不同的带标号矩阵
下表每行的两个词各自给出一份解。各词都有三个 $A$、两个 $B$、三个 $C$，跨类边数都相同。最后一位固定为 $C$，消除了对换 $A,C$ 造成的重复。

#table(columns:(1fr,2fr,1fr,2fr),align:center+horizon,
 th([编号],[站点 0 至 7],[编号],[站点 0 至 7]),
 [0],raw("AABBACCC"),[5],raw("ABCCBAAC"),
 [1],raw("AACCABBC"),[6],raw("BAAABCCC"),
 [2],raw("ABAABCCC"),[7],raw("BABAACCC"),
 [3],raw("ABABACCC"),[8],raw("BACCABAC"),
 [4],raw("ABCCAABC"),[9],raw("BACCBAAC"))

#foot[候选可以通过枚举 $3^8=6561$ 个词找到。枚举只给出构造。下一步必须覆盖八个站点互不重合、甚至不能嵌入欧氏空间的情形。]

#pagebreak()
#eyebrow[03　/　从连续空间到三个证书]
= 如何覆盖所有八点距离

令 $x=9d$，把八个站点的 28 个无序点对全部列为坐标。令 $F$ 为 15 条局部边上的 $x$ 之和，$g=96-F$。第 3 页的第 $j$ 个词给出向量 $c_j$，坐标只可能为 $0,6,8$。它们的平方范数都等于 $12 dot 36+9 dot 64=1008$。

在这十个向量里选离 $x$ 最近的 $c=c_i$，并列时任选。由等范数可知
$ v_j = norm(x-c_j)^2-norm(x-c)^2=2(c-c_j) dot x >= 0. $
这里计算的是距离表之间的欧氏距离，原八点无需欧氏嵌入。下列四个置换用 0 至 7 号站点的像表示，都保存五组三角形并置换这些中心。
#align(center)[#raw("01234567    10654327    10324657    01564237")]
三个轨道为 ${0,1}$、${2,5,6,9}$ 和 ${3,4,7,8}$。因此只须验证 0、2、3 号中心的最近区域。记 $q(w)=9 Q_d (w)=9(sum_i w_i)^2-4sum_(i<j) w_i w_j x_(i j)$。

== 如何读证书中的一个键
#block(width:100%)[
#set text(size:10.8pt)
#table(columns:(0.88fr,2.08fr),inset:(x:6pt,y:5.5pt),
 th([键],[表示的因子或整行]),
 [#raw("1, dij, uij")],[$1, x_(i j), 9-x_(i j)$],
 [#raw("tijk")],[$x_(i j)+x_(j k)-x_(i k)$],
 [#raw("eijk")],[$81-4(x_(i j)+x_(i k)+x_(j k))$，三份单位质量],
 [#raw("m") 加八位数字],[$q(w)$，各位给出依次放在八个站点的质量],
 [#raw("vj")],[$v_j$，当前中心与中心 $j$ 的比较],
 [#raw("a*b")],[上述两个非负仿射因子之积],
 [#raw("q") 加八位数字],[单独使用的 $q(w)$],
 [#raw("pabce")],[$x_(a c) x_(b e)+x_(a e) x_(b c)-x_(a b) x_(c e)$],
 [#raw("s") 加十六位数字],[前后各八位给 $r,s$，用第 5 页的分拆式],
 [#raw("bads*a")],[将本行的正整数权重乘因子 $a$，计入乘子 $D$])
]
#foot[完整权重表　#src("certificates/0.json")[中心 0]　·　#src("certificates/2.json")[中心 2]　·　#src("certificates/3.json")[中心 3]　　文件与正文固定在同一份证明版本。]

*例*　中心 0 表中的 #raw("m00023003*t023") 对应
$ 2051531919360 dot q(0,0,0,2,3,0,0,3) dot (x_(0 2)+x_(2 3)-x_(0 3)). $
两个因子分别由质量不等式和三角不等式保证非负。

#pagebreak()
#eyebrow[04　/　精确上界与取等]
= 将差额写成非负项之和

== 先处理分拆式
取任意两组非负质量 $r,s$，支撑可以重叠。置 $u=q(r),v=q(s),w=q(r+s)$。#ref(bro,7)[Bronder 引理 4.1] 中用到的分拆式 $P=2(u+v)w-(u-v)^2$ 满足
$ 2(u+v)P=q((u+3v)r+(3u+v)s)+(u-v)^2 w. $
只须按二次型展开。右侧的质量都非负。若 $u+v>0$，便有 $P>=0$。若 $u+v=0$，则 $u=v=0$，结论也成立。

== 把未知符号的项移到左边
搜索时 #raw("bads") 表示 $F-96$，不预设其正负。对每个区域，将 #raw("bads*a") 的权重乘 $a$ 后相加得到 $D$。其中 #raw("bads*1") 提供严格正的常数。其余行写成 $w_j P_j$，每个 $w_j$ 都是正整数，每个 $P_j$ 在本区内非负。三份证书给出
#fact[
$ g D = sum_j w_j P_j + 1/2(x-c)^top B (x-c), #h(9pt) (1) $
$ 0<D<=U<=25w_mu, quad 5184B-2U I succ 0. $
]
这里 $mu$ 是八个 1，$w_mu$ 是 #raw("q11111111") 的权重。对 $D$ 中的 #raw("1,d,u,t,e,v") 依次使用上界 $1,9,9,18,81,2592$ 后加权求和得 $U$。最后一项来自 $v_j <=2c dot x <=18(12 dot 6+9 dot 8)$。矩阵 $B$ 的复算见第 10 页。

#block(width:100%)[
#set text(size:10.4pt)
#table(columns:(auto,auto,auto,1fr,1fr),align:right+horizon,
 th([中心],[乘子项],[其余行],[$U$],[$w_mu$]),
 [0],[16],[182],[13757431525415424],[946855929051648],
 [2],[14],[191],[128433468896253480960],[7244990483372433792],
 [3],[15],[201],[148412825607720960],[6802007804317440])
]
于是 $g>=0$，即 $S_H<=32/3$。再用 $U norm(x-c)^2<=5184g D$ 和 $w_mu q(mu)<=g D$ 得
$ norm(x-c)^2<=5184g, quad q(mu)<=25g. #h(12pt) (2) $
若 $g=0$，则 $x=c$。由第 3 页，十个中心全部可行且取等。

#pagebreak()
#eyebrow[05　/　跨桥距离和全部最优解]
= 两边只共用一个点，为什么能对齐

每一份的得分至多为 $32/3$。若总分为 $32m/3$，每一份都必须取等。由三角不等式，距离为零的两点到任一点的距离都相同。任选两份，分别用 $a,b,c$ 与 $s,t,c$ 代表各自的三类，共用的 $c$ 就是 7 号站点。回到未放大的距离。

== 给另一侧的一点加质量
先在 $a,b,c$ 处放质量 $3,2,3$，由第 3 页得 $Q_d=0$。再在任意站点 $z$ 处加质量 $lambda>0$，得到
$ 0 <= lambda^2+4lambda (4-3d(a,z)-2d(b,z)-3d(c,z)). $
除以 $4lambda$ 并令 $lambda$ 趋于零，故对每个 $z$ 都有
$ 3d(a,z)+2d(b,z)+3d(c,z)<=4. #h(12pt) (3) $
设 $u=d(a,s)$。取 $z=s$，三角不等式给 $d(b,s)>=2/3-u$，而 $d(c,s)=8/9$。式 (3) 左边至少为
$ 3u+2(2/3-u)+3 dot 8/9=4+u. $
故 $u=0$。再取 $z=t$，此时 $d(a,t)=d(s,t)=2/3$，左边为 $4+2d(b,t)$。所以 $b$ 与 $t$ 也重合。任意两份的三个类都一一对齐。

#fact[*共点定理*　各份任选一个词，在同一组三个平面点上摆放，全局可行。两组不同选择至少在一份上给出不同的距离。由上面的唯一性，$G_m$ 的极值为 $32m/3$，最优矩阵数恰为 $10^m$。]

== 一百个矩阵为何只分六类
对 $m=2$，7 号是线图唯一割点，删去后剩两个连通分量。可各自施行局部自同构，也可交换两侧。每份中 7 号是唯一的二度站点，故可固定 7 号。#src("crosscheck.py")[枚举其余七点的置换]给出第 4 页的全部四个局部自同构，三个局部轨道大小为 2、4、4。取无序轨道对，得到六个全局轨道，大小为
$ 4, quad 16, quad 16, quad 16, quad 16, quad 32. $

取两侧同一轨道，大小为该轨道大小的平方，故得到 $2^2,4^2,4^2$。两侧来自不同轨道时，交换会将有序对数加倍，故另有 $2 dot 2 dot 4, 2 dot 2 dot 4, 2 dot 4 dot 4$。六者相加正好等于 100。

#pagebreak()
#eyebrow[06　/　稳定性]
= 总分接近极值，能否控制每一对距离

令 $Delta=32m/3-S_(G_m) (d)$，回到 $x=9d$，记 $R=9 sqrt(Delta)$。$R=0$ 已由第 6 页处理。以下设 $R>0$。各份按第 4 页各选一次最近中心。局部损失 $g_j$ 满足 $9 sum_j g_j=R^2$。由式 (2)，所有份内部到各自中心的误差平方总和至多 $576R^2$，故每个局部坐标误差至多 $24R$。

== 把局部估计传到另一份
在任意一份 $S$ 的八个单位质量之外，给任意站点 $z$ 增加质量 $lambda=R/2$。将 $mu$ 延拓为其余站点取零，则式 (2) 给出
$ 0<= q(mu)+2lambda (72-2 sum_(i in S) x_(i z))+9lambda^2, quad q(mu)<=25R^2/9. $
移项即有 $sum_(i in S) x_(i z) <=36+(25/18+9/8)R<=36+3R$。

第一份的三类分别记为 $a,a_1,a_2$ 与 $b,b_1$ 及 $c,c_1,c_2$，其中 $c$ 是共用点。第二份取代表 $s,t,c$。记 $u=x_(a s), v=x_(b t)$。令 $z=s$，三类和的下界依次为
$ 3u-x_(a a_1)-x_(a a_2), quad x_(a b)+x_(a b_1)-2u, quad 3x_(c s)-x_(c c_1)-x_(c c_2). $
加起来并移项，得
$ u <= 3R+x_(a a_1)+x_(a a_2)+(6-x_(a b))+(6-x_(a b_1)) \
    + x_(c c_1)+x_(c c_2)+3(8-x_(c s)). $
七个误差来自不同局部坐标，系数平方和为 15。由柯西不等式，加权和至多 $24sqrt(15)R<=93R$，所以 $u<=96R$。

再令 $z=t$，用 $x_(a t)>=x_(s t)-u$。同理，
$ 2v <= 3R+3u+x_(a a_1)+x_(a a_2)+x_(b b_1)+x_(c c_1)+x_(c c_2) \
     + 3(6-x_(s t))+3(6-x_(c t)). $
此时系数平方和为 23，故 $2v<=(3+288+116)R$，从而 $v<=204R$。

#fact[对任意跨份点对，把第二点换成本份代表，再换成第一份同类代表，最后使用第一份的局部误差。总误差至多 $(24+204+24)R<=256R$。除以 9，所有点对就都与*同一个*最优矩阵 $d^ast$ 相差至多 $256sqrt(Delta)$。]

#pagebreak()
#eyebrow[07　/　不能改进的次数与十顶点分类]
= 平面上就能看出平方根次数的极限

仍用两份，并都用 0 号词。将平面三角形改为
$ d(A,B)=d(B,C)=z=2/3+h, quad d(A,C)=4z(1-z), $
其中 $0<h<=1/12$。底边长严格介于 0 与 $2z$ 之间，故可在平面实现。对任意三类总质量 $a,b,c$，直接展开得
$ Q_d=(b+(1-2z)(a+c))^2+4z(1-z)(a-c)^2. $
取 $a=c=1/(4z)$，$b=1-1/(2z)$，这三者非负，总和为 1，且 $Q_d=0$。因此 $C(d)=1$。两份的总分为
$ 16z+48z(1-z)=64/3-48h^2. $
每个最优矩阵的每个坐标只能是 $0,2/3,8/9$。一个 $A,B$ 坐标的值 $z$ 到这个集合的距离为 $h$。若误差上界可以写为 $M Delta^alpha$，$M$ 与扰动无关，就有 $h<=M(48h^2)^alpha$。令 $h$ 趋于零可知 $alpha<=1/2$。这里没有主张 256 是最佳常数。

== 十顶点上的共同缺口
#ref(lep,4)[Lepiarz] 的十顶点分类与 #ref(bro,1)[Bronder] 的 Petersen 图结果合起来，使桥图的计算有一个直接后果。对所有不能三边染色的十顶点简单三正则图，线图的托勒密缺口恰为
$ 10 dot 9/4-64/3=7/6. $
其中每个三角形的 $9/4$ 上界来自三个单位质量。我们#src("small_orders.py")[重新枚举]，利用标号对称性固定顶点 0 的三个邻居。筛去可分解成三组不交完全匹配的图，余下与两个模型逐一核对。

#table(columns:(1fr,1fr,1fr,1fr),align:center+horizon,
 th([固定邻居后],[可三边染色],[桥图],[Petersen 图]),
 [133 105],[131 395],[1 350],[360])
#foot[两个模型有相同极值。桥图线图有 100 个带标号最优矩阵，Petersen 图线图有 150 个。此处不解决任意顶点数的最佳统一缺口。]

#pagebreak()
#eyebrow[08　/　条件性推论]
= 从谱空间回到图张量

图 $K$ 的每条边放一个 $n$ 维恒等矩阵，取张量积，再合并同一站点的指标，得到 $T(K,n)$，其中 $n>=2$。渐近秩 $tilde(R) (T)$ 是第 $k$ 个张量幂的秩开 $k$ 次方后的极限。谱对偶与乘法性给出 #ref(tom,31)[Tomar 式 (23)]
$ tilde(R) (T(K,n))=n^(tau(K)), quad tau(K)=max_F sum_(i j in E(K)) d_F (i,j). $
这里 $F$ 遍历归一化谱点，$d_F (i,j)=log_2 F(E_(i j) (2))$，$E_(i j) (2)$ 是 $i,j$ 间的二维恒等矩阵，其余站点附一维因子。

== 上界必须约束每一个谱点
使用 #ref(tom,9)[Tomar §2.3] 所列外部结果。#urlto(oai)[OpenAI 欧氏张量几何]第 2.2 节、推论 3.4 与定理 4.3 分别对应 (H1)、(H5)、(H6)。先合并距离为零的站点，保价延拓到测地空间，再由非正曲率得到 CAT(0) 距离。

#ref(tom,33)[Zhou 的质量界与 Tomar 定理 8.3] 给出 $C(d_F)<=1$。按该文的证明，在有限域还使用 (H3) 的标量扩张，无限域可省去。因此
$ tau(G_m)<=kappa(G_m)<=kappa_P (G_m)=32m/3. $

== 下界来自三方分组
把每份的同名类合并成三方。合并不会增加渐近秩，类内边只产生非零的局部向量。剩余三条线维数为 $n^(4m), n^(6m), n^(4m)$。由 #ref(tom,32)[Tomar 定义 8.1、命题 8.2]，使用 (H13) 中矩形矩阵乘法的下界。因 $(6+4)4>6 dot 4$，得
$ tau(G_m)>=omega(4m,6m,4m)
=m (4 dot 6+6 dot 4+4 dot 4)^2/(4 dot 4 dot 6 dot 4)=32m/3. $
故在上述五项前提下，$G_m$ 的图张量渐近秩是 $n^(32m \/ 3)$。特别地，桥图线图的指数为 $64/3$。

#fact[*为什么不能直接用平面构造谱点*　第 3 页三角形有 $C(d)=1$，但半周长为 $10/9$。OpenAI 定理 1.1 按平均宽度给共享比特定价，在三点上恰是半周长。归一化会把三边都除以 $10/9$，故该构造本身给不出所需下界。]

#pagebreak()
#eyebrow[09　/　证明的可复核部分]
= 怎样复核有限整数计算

附录完整列出三份证书的 619 行。按第 4 页解码，令 $R=g D-sum_j w_j P_j$。计算只涉及二次多项式。以下两种方法给出式 (1) 所需的全部检查。

== 直接展开与反向插值
*第一种*　#src("verify.py")[展开系数]，写成 $R=1/2 y^top M y$，其中 $y=(1,x)^top$。对角系数加倍，非对角系数对称填入。核对 $M (1,c)^top=0$，于是 $R=1/2 (x-c)^top B (x-c)$，其中 $B$ 是右下块。对 $B$ 和 $5184B-2U I$ 做无分数消元，检查每步整除、每个顺序主子式均为正。再逐区检查 $U<=25w_mu$。

*第二种*　#src("crosscheck.py")[重新生成图和候选词]，颠倒坐标次序。设 $e_i$ 为标准基向量，在 $c,c plus.minus e_i,c+e_i+e_j$（$i<j$）求值。每区 $1+56+378=435$ 个值唯一确定常数、一次项及对称二次项。核对常数与一次项在中心为零，再用有理数逆序做 Schur 补。两套程序不相互导入。

具体地，写 $R_h=R(c+h)$。先验证 $R_0=0$ 和 $R_(e_i)=R_(-e_i)$，再取
$ B_(i i)=2 R_(e_i), quad B_(i j)=R_(e_i+e_j)-R_(e_i)-R_(e_j) quad (i<j). $
这样可在不信任任何搜索程序的情况下，仅凭本稿重建矩阵。

== 整数平方和与 Lean
#src("render_lean.py")[见证生成器]先预留部分对角量，舍入三角因子，剩余对角占优矩阵用单坐标和两坐标和差的平方表示。每区把 $5184B-2U I$ 拆为 434 个带整数权重的平方。Lean 检验式 (1) 乘 10368 后的恒等式。由于 $U>0$，此处只须剩余矩阵半正定。

#src("lean/Algebra.lean")[位编码]将 0 号留给常数，1 至 28 号留给点对。对称展开后把有序项放在 $i+32j$ 和 $j+32i$ 位，基数为 $2^128$。先证系数绝对值总和小于基数，再证编码整数为零。最低位系数是基数的倍数且绝对值更小，必为零。逐位剥离，归纳得到实数恒等式。

#fact[*发现与证明*　#src("discover.py")[数值搜索]从在中心取等的行、非负仿射因子的乘积及含 $F-96$ 的行出发。用半正定规划寻找驻点及正定余项，反复增大小权重行的代价，最后用有理消元恢复驻点。复核只需整数表，无需优化器或容差。]

#pagebreak()
#eyebrow[10　/　复现、来源与责任]
= 复核入口与引用范围

#src("README.zh-CN.md")[果园的复核说明]与本稿附录对应。页脚链接固定到提交 #raw("1c517d4")。从该版仓库根目录运行第一条命令，只用 Python 3.10 以上标准库。接着四行构建并重放 Lean 证明，首次取得依赖需要联网。

#block(inset:(x:11pt,y:8pt),width:100%,fill:rgb("#f1f5f7"))[
#set text(font:"Consolas",size:10.4pt)
#set par(leading:0.56em)
#raw("python orchard.py verify etg --full\n\ncd cases/etg/lean\nlake update && lake exe cache get\nlake build\nlake env lean --run ReplayProject.lean",block:true)
]
#src("lean/OrchardETG.lean")[19 个目标]覆盖放大距离上的实数约束、上界、取等、计数、共点推广、稳定性和扰动族。Lean 4.19.0 与 mathlib v4.19.0 的#src("checks/lean-check.txt")[编译]使用本地依赖缓存。#src("checks/kernel-replay.txt")[同一内核重放]仅预载上游依赖。图与代码的翻译、六个轨道、文献优先权和外部张量结果须另核。

== 主要文献与分工
#block(width:100%)[
#set text(size:10.95pt)
#set par(leading:0.86em,spacing:1.12em)
*1　OpenAI*　#urlto(oai)[Euclidean geometry in the asymptotic spectrum of tensors]，2026 年 11 月 24 日。定理 1.1、第 2.2 节、推论 3.4、定理 4.3。矩形指数另见#urlto("https://github.com/openai/math/blob/3344da5/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L50-L61")[相关实现]，本文按第 2 项的 (H13) 连接渐近秩，未在此重编译上游工程。

*2　Tejasvi Singh Tomar*　#urlto(tom)[Euclidean prices for tensors and graphs]，2612.00226v8，第 9、31–33、50、83 页与附录 C。原问题、分组值、谱论和域条件。

*3　Przemysław Lepiarz*　#urlto(lep)[Ptolemaic gaps for line graphs of class-two cubic graphs]，2612.02049v1，第 3–4 页。局部图、先前的界和小阶分类。

*4　Justin Bronder*　#urlto(bro)[The Ptolemaic and CAT(0) edge sums of the line graph of the Petersen graph are 64/3]，2612.03183v1，第 1、7–10 页。本文沿用分拆式与分区二次证书方法。

*5　背景*　#urlto("https://arxiv.org/abs/0705.1042")[Foertsch、Lytchak、Schroeder] 的托勒密性质，#urlto("https://arxiv.org/abs/2610.34273")[Huanyi Zhou] 的质量界。更多版本和查新记录见#src("sources.zh-CN.md")[文献说明]。
]
#fact[*请重点复核*　八点目标和标号是否与图 1 对应，跨桥估计是否覆盖所有点对，五项前提是否适用于所取的域。检索截至 2026 年 12 月 21 日，欢迎指出早于本稿的同一上界和取等分类。]

#foot[署名与披露　Orchard contributors。研究方向与投稿由项目方指定。同一 OpenAI Codex 助手研读、推导、编程、形式化、复查及排版。尚无人工逐项核查或独立评审记录。]

#pagebreak()
#let sheet(id,section)={
  let file = "certificates/" + str(id) + ".json"
  // Keep weights as decimal text, even where an integer exceeds 2^63 - 1.
  let lines = read(file).matches(regex("\"([a-z0-9*]+)\"\\s*:\\s*([0-9]+)"))
  let all = lines.map(m=>m.captures).sorted(key:p=>p.at(0))
  assert.eq(all.len(), if id==0 {198} else if id==2 {205} else {216})
  let mid = calc.ceil(all.len()/2)
  let start = if section == 1 { 0 } else { mid }
  let stop = if section == 1 { mid } else { all.len() }
  let split = start + calc.ceil((stop - start)/2)
  let series(vec) = {
    set text(size:9.45pt,font:"Consolas")
    set par(leading:0.5em)
    table(columns:(1fr,auto),align:(left+horizon,right+horizon),stroke:none,
      inset:(x:4pt,y:2.05pt),
      fill: (_,y)=>if y==0 {haze} else if calc.rem(y,2)==0 {rgb("#f3f6f8")},
      th([键],[整数权重]),
      ..vec.map(el=>(text(el.at(0)),text(str(el.at(1))))).flatten())
  }
  eyebrow([附录　/　可独立抄录的整数证书 #h(1fr) #src(file)[原始 JSON]])
  heading(level:1)[中心 #id　·　第 #(start+1) 至 #stop 行]
  grid(columns:(1fr,1fr),gutter:14pt, series(all.slice(start,split)),series(all.slice(split,stop)))
  foot[本区共 #all.len() 行，按键名排序，先左后右。键名解码见第 4 页，乘子与界见第 5 页，重建方法见第 10 页。]
}
#for (i,id) in (0,2,3).enumerate() {
  if i>0 {pagebreak()}
  sheet(id,1)
  pagebreak()
  sheet(id,2)
}
