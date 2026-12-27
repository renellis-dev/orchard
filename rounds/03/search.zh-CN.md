# 选题、查新与排除记录

[果园第三轮](README.zh-CN.md)　·　2026-12-28，北京时间　·　[检索式与返回链接样本](evidence/queries.json)　·　[原文版本及内容摘要值](evidence/sources.json)　·　[逐篇账本](evidence/attempts.csv)

## 这一轮怎样数

一项需要一篇不同的目标论文、一条可检查的问题、具体求解或证明尝试、可复核的输出，以及对推论的限制。十篇按主文献编号，补充文献、同一论文的多种优化目标、额外证书、改进失败均不另计。研究主线是把已成熟的方法带到另一个具体问题去试。本轮允许早年论文和预印本，按探索样本记录，与首轮有时间和发表状态限制的主样本分开。没有证明原领域的研究者从未使用过这些方法。

起初只确定了 01 至 04 四题的输入和目标。其余六题随结果和查新滚动选择。覆盖公开数据可读、易于有限验证的工作，明显偏向离散结构。个别问题是在复算和查新之后才提出。这里没有预注册、随机抽样、同预算盲测或独立审稿。不以十题作为成功率分母。

## 检索从哪里开始

在 2026 年 12 月 28 日整理了当月六个分区的标题记录。下列网址会随日期变动，表中数字为当时取样值。分区可重叠，按编号合并得 4,415 条。清单用来找题，未逐篇阅读全文。另检索历年论文、作者页面、后续研究和公开计算库。

| 分区清单 | 标题条数 |
|---|---:|
| [离散数学 cs.DM](https://arxiv.org/list/cs.DM/2026-12?show=2000) | 230 |
| [组合数学 math.CO](https://arxiv.org/list/math.CO/2026-12?show=2000) | 1,841 |
| [数学史与综述 math.HO](https://arxiv.org/list/math.HO/2026-12?show=2000) | 32 |
| [光学 physics.optics](https://arxiv.org/list/physics.optics/2026-12?show=2000) | 560 |
| [大众物理 physics.pop-ph](https://arxiv.org/list/physics.pop-ph/2026-12?show=2000) | 14 |
| [量子物理 quant-ph](https://arxiv.org/list/quant-ph/2026-12?show=2000) | 2,000，达到单页上限 |
| 合计，未去重 | 4,677 |

[分区编号](evidence/sources.json)保留在 title_lists 的 ids 字段。4,155 个编号只出现一次，258 个出现两次，2 个出现三次。按编号对照，十篇主文献中只有 05、08、09 出现在这六份清单。05 同时列在 cs.DM、math.CO、math.HO，08 列在 cs.DM、math.CO，09 列在 math.CO。其余七篇来自当月清单之外。这个交集只表示编号重合，不能还原最初发现每篇论文的途径。

另存有 69 批、79 条网页检索式和 114 条样本链接（批间可重复）。每批先取返回文本里能识别出的前五个不同链接，再仅保留选定学术站点中不带查询参数的 HTTPS 链接。url_count 是筛选和截取前能识别的链接在该批内去重后的条数，不能反推搜索引擎命中总数。查询日志不包括直接开页、文内引用追踪、六份标题清单及代码仓库读取。共核过 37 份 PDF 的文件记录，包括被排除的材料。仓库保留使用的数值、代码、来源链接与指纹。前两轮论文账本、200 篇筛选表、240 篇和 30 篇留出表及第二轮总览，按十个 arXiv 主编号逐字检索，未发现编号重合。标题异名、期刊与预印本映射仍可能漏检。

## 从论文到实际尝试

批次号从 1 开始，指向[查询日志](evidence/queries.json)。每题正文标出具体段落、原口径、证书和负结果。

| 题 | 主文献与定位 | 检索批次举例 | 对先例与范围的处理 |
|---|---|---|---|
| [01](notes/01.zh-CN.md) | [Ma 等，表 II](https://arxiv.org/abs/2601.10059v1) | 4、19、24、26、69 | 原文已有路径模型。分开算原表路径、覆盖缺口、修复表路径。 |
| [02](notes/02.zh-CN.md) | [Jeong 等，表 II 至 VII](https://arxiv.org/abs/1205.1299v1) | 17、69 | 只用给出的 500 场和有向矩阵。规则有歧义的地方报告三种条件。 |
| [03](notes/03.zh-CN.md) | [Park，§2、4、6](https://arxiv.org/abs/2609.05536v1) | 16、25、42、44、66 | [OEIS](https://oeis.org/A391236) 晚于原稿。六阶总数撤回新意判断，另问最少提示。 |
| [04](notes/04.zh-CN.md) | [Bonato 等，§2](https://arxiv.org/abs/2505.10727v1) | 18、21 至 23、27、68、69 | [已有固定 k 证明](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Graph/Hypercube/LiminalBurningFixedCapacity.html) 是对照。研究首次再省一轮的门槛。 |
| [05](notes/05.zh-CN.md) | [Roldán，观察 5.6、猜想 6.3](https://arxiv.org/abs/2612.12915v1) | 41、43、45 | [三块偏差公式已有证明](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Geometry/Polygons/Roldan/Main.html)，本轮推取等密度。 |
| [06](notes/06.zh-CN.md) | [Waegell、Aravind，表 5](https://arxiv.org/abs/1309.7530v3) | 30、38、40、58 | [后续工作](https://arxiv.org/abs/1709.05430v1) 已有更大临界集。147 仅限每条射线恰出现两次的奇数基证明。 |
| [07](notes/07.zh-CN.md) | [Rajamäki、Koivunen，完整和阵列](https://arxiv.org/abs/1803.02219v2) | 35、37、39、64 | 互换两个目标的优先级，原文最少传感器纪录不变。 |
| [08](notes/08.zh-CN.md) | [Nishida，附录 A](https://arxiv.org/abs/2612.00585v1) | 46、49 | 75 点挑战未成。[Yu 的 80 点上界](https://hexagonmath.org/2612.09183v1) 是 Hexagon 编号，未重放。 |
| [09](notes/09.zh-CN.md) | [Kırtışoğlu，推论 4.7](https://arxiv.org/abs/2612.31272v1) | 50、52 至 57、59、61 至 63、67 | 对照 [Han 等原猜想扫描件](https://combinatorialpress.com/article/ars/Volume%20124/volume-124-paper-6.pdf#page=18)。奇边反例已经存在，追问最小尺寸与完整截面分类。 |
| [10](notes/10.zh-CN.md) | [Benítez-Bobadilla 等，§3.2](https://arxiv.org/abs/2611.15124v1) | 51、60、65 | 同时核对 [Suvagiya](https://arxiv.org/abs/2612.00048v1) 的一般上界。只对 m=9 报确值。 |

## 保留但不计的路径

- [七个格方向的切换分量](https://arxiv.org/abs/2612.31774v1) 及[棋盘上王与若干马](https://arxiv.org/abs/2612.15793v1) 的主要存在性问题已有结论。未将重读论证计入尝试数。
- [数独的唯一提示问题](https://arxiv.org/abs/2612.06985v1) 帮助提出 03 的问题。实际有限方法参照[数独的击中集搜索](https://arxiv.org/abs/1201.0749)。本次没有求新的数独纪录。
- [平面格点的筹码收集](https://arxiv.org/abs/2612.32412v3) 和[目标 Ramsey 数](https://arxiv.org/abs/2612.02508v3) 只作候选阅读，未形成可验的独立推进，不计。
- 08 的全局直接搜索、02 的若干受限价窗、03 初始通用求解、07 若干大尺寸搜索失败，均记在各题相应口径下。未把时间上限当作不可能性证明。

## 如何看待优先权

搜索中“没找到”只表示这些入口和关键词没有定位到。最清楚的反例是 03，搜索摘要停在五阶，直接打开序列表并逐项比对才看到六阶已有结果。检索记录允许下一位复核者继续追查。公开时间、同行评议、原始输入复原、程序正确性和结论最先提出的时间各自需要单独证据。
