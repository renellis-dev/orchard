# 从《算术张量几何》到四方精确提取

[算术张量几何](README.zh-CN.md) · [中文主证明](proof.zh-CN.md) · [英文全文](proof.md)

研究日期为 2026 年 12 月 21 日。下文把原文命题、本稿推导和查新边界分开记。原文页码均指相应版本的 PDF。本稿页码参照 [16 页中文排印稿](proof.typ)，两项主结果另可在仓库直接阅读。

## 1　两道原题

题目来自 Tokuhiro Eto 的 [The Integers We Thought We Knew](https://hexagonmath.org/2612.04265v1)，副题为 *Arithmetic Tensor Geometry through the Proofs of Alpöge and OpenAI*。版本为 Hexagon 2612.04265v1。原文的若干交叉引用把命题、注和推论统称为 theorem，以下用印在正文上的标题与页码定位。

| 原文 | 已有结果 | 本稿回答 |
|---|---|---|
| [§7.6，第 36 页](https://hexagonmath.org/pdf/2612.04265v1#page=36) 和[命题 C.11 之后，第 61 页](https://hexagonmath.org/pdf/2612.04265v1#page=61) | 对非零有理参数，速率至多 2。等于 2 等价于目标是源的渐近限制。作者已有平面正方形上的满值，指出逆向推到速率仍未知。 | 对所有非零有理参数，速率等于 2。并证明去掉外部直和、允许每边损失次线性比特时的实数极限。 |
| [推论 C.6 之后，第 58 页](https://hexagonmath.org/pdf/2612.04265v1#page=58) | 对符号情形，三份输入给出维数和至多 9。是否能达到 4 × 5 明列为未知。 | 不能。进而排除 3 × 6，构造 4 × 4，得到恰好 16。 |

原文在[第 32 页](https://hexagonmath.org/pdf/2612.04265v1#page=32)给出位置顺序、CZ 与直线路径簇态间的基变换。文中所用的是有理数上的线性限制，允许每个人联合操作自己持有的多份输入。若把问题改成保持范数的量子门或限定每个输入只准选行选列，解答不再直接适用。原作者在[命题 C.13](https://hexagonmath.org/pdf/2612.04265v1#page=61)已经排除了不合并基向量的单次对角捷径。

## 2　OpenAI 文章中真正用到的步骤

主文为 OpenAI 的 [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026)，标题页署 12 月 9 日，仓库发布目录标 12 月 11 日。[原始 LaTeX](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex) 可按下面的行号复查。

| 位置 | 原文提供什么 | 在本稿中做了什么 |
|---|---|---|
| [§3.1–3.2，源码第 583–679 行](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L583-L679) | 单腿线性限制、直和、按位置合并的张量积、谱点、严格不等式推出统一常数倍比较。有限泛函给出谱空间，可合并距离为零的位置。 | 从四个固定位置的全部谱点出发。通过加一个二值直和把非严格比较变严格，用固定长度的大块吸收这 1 比特。 |
| [推论 4.1，式 (4.2)，源码第 736–762 行](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L736-L762) | 在任意谱空间，只要一组读者能分别认出同一标签，就能把标签熵和分块泛函值的均值加起来作为下界。 | 行号可在前两腿分别读取。固定行后，另外两腿系数是非奇异的对角矩阵，块值完全可算。对均匀行号得到目标的全部谱点下界。推广到多组时，按各组对角张量的谱值递减顺序读取。 |
| [§7.1，第 24–25 页，源码约第 1870–1908 行](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1870-L1908) | 先通过插值强制一个整数等式，再使另一个局部可加的量变成平方。聚合平方为零时，每一块都精确匹配。 | 取两个读者，引入一个候选行号和两个输出指标。用 3 个位置的共同标签完成插值，第四个位置保持固定。完成整轮插值后再回收标签，给出有理数上的四个实际线性映射。Lean 证明走的是这条路线。 |
| [§5.1，引理 5.2，第 12–13 页](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12) | 逼近允许一部分误差高度整除，另一部分实绝对值很小。奇行列式和奇异值估计强制保留足够多的秩。 | 在固定维数的扩展问题中，从原来的秩结论保留下界的常数比例，再用同一次选基产生一个对所有子集都有效的熵分布。 |
| [伴随论文 Adelic comparison，定义 A.2 和引理 A.3](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=8) | 对分块的局部计算施加更明确的高度和组合要求。 | 先固定容差，再固定有限个块长，随后统一清分母。避免把大规模插值产生的有理系数直接当成线性高度。 |

第 3–4 页的构造里，局部出现负幂，整轮插值后不再有负幂。给同一轮的并行块共用参数是合法的。若在完成该轮插值前把三个仍可能不同的标签直接送给下一轮，所得张量会多出错误项。复核包里的 `compose.py` 给出一项应为 0、实得 $-45/2$ 的反例。形式证明将每一块的所有指数上移一个固定量以便使用自然数，仍先插值再串联。

## 3　其他章节与适用范围

- [§§1–2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=1) 从几何代价和两种误差切入。单个切割上的秩可给出障碍，但把不同切割的对数秩相加，不一定保留处理直和所需的估计。本文三份上界要利用维数和等号时的结构，分别看展平秩不够。
- [§§5–8](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12) 将高精度的共享指标下界、边界上的可恢复性和大区域内重复铺设的网络联系起来。精度、区域尺度和块长的先后顺序很重要。在本问题里直接证明四个位置的限制，避免从某个几何最优值跳到全体谱点的结论。
- [§§9–15](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=34) 关于平坦区域维数归纳、内部导线压缩、置换路由及恢复的论证服务于更广的几何结论。这里不需要对这些步骤增加假设。
- [§§16–17 和附录](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=75) 处理不同赋值处的逼近、矩阵乘积、有限阿贝尔群编码与外幂。另两篇关联文献中，[Simultaneous adelic comparison and arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026) 仅作版本与研究脉络对照。这里没有逐行核验整套论文的数论结论。

## 4　补充问题与查新

[注 C.16，第 62 页](https://hexagonmath.org/pdf/2612.04265v1#page=62) 的两处讨论分别对应 PDF 第 7–8、14 页。这里将逐项重排理解为每个直和项可另选置换。符号情形的三项等式说明此前的精确下界在这个模型中不保持。它不决定该模型的渐近最小指数。该页关于两种边配对之和的有理轨道，本文给出从维数 3 起生效的两项秩证明，维数 2 由原文例子达到。它不决定该例在任意平面泛函下的值。

截至研究日期，按文题、作者、编号、CZ 和四比特线性簇态、两对 EPR 的渐近限制与三份精确提取、可读标签、正方形与模比较等组合，检索了公开网页、可检索的论文记录与 OpenAI 公开材料。原文版本很新，可能有未被索引的同期工作、其他语言表述或早已等价的定理。**可确认的是上述 v1 明列问题状态，并且给出的形式命题通过了本地内核检查。首创性、定义转译与独立评议须分别判断。**
