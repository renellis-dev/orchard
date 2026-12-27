# 果园更新 · Orchard updates

[中文首页](README.zh-CN.md) · [English home](README.md)

## 2026-12-28 · 算术张量几何续篇 · Arithmetic and spectral geometry

[中文索引](cases/atg/2026-12-28/README.zh-CN.md) · [English index](cases/atg/2026-12-28/README.md) · [合订本 / Proof volume](cases/atg/2026-12-28/volume.pdf)

* 新增三页书问题、重叠张量的偶数阶结果、星形目标与矩阵乘法转换等 20 篇研究稿。保留旧版证明，区分原文结论、本稿推导和外部前提。独立审稿与优先权核实仍待进行。
* The offline `python orchard.py verify atg --full` command adds 19 finite checks. The new Lean build covers 245 named statements under explicit hypotheses. The full spectral theory and the prose arguments remain separate. No pilot or round data changed.

## 2026-12-28 · 第三轮跨学科发现 · Round 3

[第三轮](rounds/03/README.zh-CN.md) · [Round 3](rounds/03/README.md) · [十题账本](rounds/03/evidence/attempts.csv) · [Verification](rounds/03/verification.md)

* 新增十篇主文献的研究札记、点火附录、选题记录和可离线重建的交互网页。记录四棋子图的 45 个状态、棒球赛程的两种连打规则、幻图辨认的 8 格和 5 格界，以及立方格换点的局部排除。保留原始假设、已知先例与未决范围。
* `python orchard.py verify round3` runs the ten standard checks. Add `--full` to test damaged inputs and rebuild the offline notebook in memory. CP-SAT and C# runs are separate. The earlier evidence snapshots and their digest entries are unchanged.

## 2026-12-22 · 第二轮与知识传播效率 · Round 2 and knowledge diffusion

[第二轮](rounds/02/README.zh-CN.md) · [Round 2](rounds/02/README.md) · [知识传播效率](diffusion/README.zh-CN.md) · [Knowledge diffusion](diffusion/README.md) · [复核指南 / Verification](rounds/02/verification.md)

* **跨学科发现**　增加氢化锂的删项、负载和多份构造，黄河三角洲的目标与近优敏感性，以及排程、氢化铍、星表和分类指标的研究。四组不同抽样保留各自的分母、补查和阴性结果。首轮快照保持原样。
* **知识传播效率**　独立归档天文检索对照、量子测量软件与论文的时间差、森林制图的技术报告与程序版本。保留漏检、右删失和事后查得的更早应用。中英文首页和研究计划同步更新。
* **Discovery** adds LiH robustness and composition, wetland sensitivity, scheduling, measurement design, astronomy and classification. The new samples retain their own denominators and null results. The pilot snapshots remain unchanged.
* **Diffusion** now has an independent research page, event ledgers and bilingual figures. Run `python orchard.py verify diffusion` and `python orchard.py verify round2 --full` from the root. Catalogue replay, Lean and a PowerShell sweep are separate.

## 2026-12-21 · 欧氏张量几何

[十顶点桥图](cases/etg/README.zh-CN.md) · [17 页中文送审稿](cases/etg/paper.zh-CN.pdf) · [中文证明](cases/etg/proof.zh-CN.md) · [English proof](cases/etg/proof.md) · [原文与查新](cases/etg/sources.zh-CN.md)

[Tomar 点名的另一张十顶点图](https://hexagonmath.org/pdf/2612.00226v8#page=50)原有上下界相差 $1/15$。我们在每侧证出 $32/3$ 的精确界，再用取等处的质量约束确定跨桥距离。整张线图的托勒密最大值为 $64/3$，有 100 个带标号的最优距离矩阵，按图的对称性合并为 6 类。

- 推广到 $m$ 份共点，最优值为 $32m/3$，最优矩阵有 $10^m$ 个。给出与份数无关的平方根稳定性界及次数不能提高的例子。
- [Lean 内核重放](cases/etg/checks/kernel-replay.txt)覆盖几何命题。图张量的渐近秩结论沿用外部谱理论与矩形乘法的五项前提。独立评审与先例核查仍需继续。
- [PDF 附录复核](cases/etg/check_appendix.py)从第 12–17 页读回全部 619 行，再用纸面数据重做两套计算。
- `python orchard.py verify etg --full` 用标准库跑两套证书计算、十顶点图分类和重建检查。另见[算术张量几何的 16 页中文稿](cases/atg/paper.zh-CN.pdf)。

The new [Euclidean tensor geometry study](cases/etg/README.md) closes the $1/15$ gap for the cubic bridge. It gives exact optima, counts and stability for all numbers of copies sharing a port. The [tensor application](cases/etg/proof.md#7-tensor-consequence-and-the-role-of-euclidean-geometry) is conditional. The formal proof covers normalized real distances. These research drafts are separate from the pilot.

## 2026-12-21 · 算术张量几何

[进入新模块](cases/atg/README.zh-CN.md) · [中文主证明](cases/atg/proof.zh-CN.md) · [原文与查新](cases/atg/sources.zh-CN.md)

在氢化锂那道题里，排出 17 组只做完了一半，还得证明 16 组不可能。这次也有同样的一道坎。用一张小表能把三份符号张量变成两对各有 4 种取值的独立标签。可要证明最优，得排除四个人各自使用**任意有理矩阵**时可能做得更好的情况。

- **恰好三份。** [Eto 第 58 页](https://hexagonmath.org/pdf/2612.04265v1#page=58)问能否提取 $4\times5$。我们证明它和 $3\times6$ 都不可行，最大维数积就是 **16**。可以从[这张图](cases/atg/blocks.svg)开始手算。
- **允许联合处理很多份。** 同一例子的三份最优方案重复使用，每份只能得到 $4/3$ 比特。借用 OpenAI [《Arithmetic tensor geometry》第 7 节](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1870-L1908)的办法，先完成插值再回收共享标签，极限达到 **2 比特/份**。这对 [Eto 定义](https://hexagonmath.org/pdf/2612.04265v1#page=36)中的每个非零有理参数都成立，完全不借外部标签时也达到同一极限。
- **保留一个失败例。** 过早回收标签会在应当为零的位置产生 $-45/2$。新模块把这条错误捷径变成了[回归检验](cases/atg/compose.py)。

从仓库根目录运行以下命令。第一条复算有限例子，第二条还从路径图重建三份簇态、核对分组和图示。两者仅用 Python 3.10+ 标准库。

~~~sh
python orchard.py verify atg
python orchard.py verify atg --full
~~~

两道主问题、无辅助极限和两条补充结论已通过 [Lean 4 内核检查](cases/atg/README.zh-CN.md#两层复核)。一般稀疏矩阵与多标签的推广另有书面论证。形式定义与原题的对应、同行评议和优先权仍需独立审查。本模块独立于首轮的 100 篇样本和十篇主试，两份历史快照保持原样。

## 2026-12-21 · Arithmetic tensor geometry

[Explore the module](cases/atg/README.md) · [Full argument](cases/atg/proof.md) · [Reproduce the checks](cases/atg/README.md#reproduce-the-checks)

The LiH study needed a construction with 17 groups and a proof that 16 could never suffice. The new case has a similar challenge. A small table gives two independent four-valued labels from three signed tensors. Proving optimality means covering **arbitrary rational matrices** at all four sites.

- **Exactly three copies.** [Eto's question on p. 58](https://hexagonmath.org/pdf/2612.04265v1#page=58) asks if $4\times5$ is possible. We exclude both $4\times5$ and $3\times6$. The [sixteen block sums](cases/atg/blocks.svg) attain the maximum product, **16**.
- **Many copies.** Repeating the optimal three-copy protocol gives $4/3$ bits per input. Adapting [OpenAI's square construction](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1870-L1908), we first finish interpolation and then reuse a common label. The [extraction rate](https://hexagonmath.org/pdf/2612.04265v1#page=36) reaches **two bits per copy** for every nonzero rational parameter. The same limit holds without external labels.
- **A failing shortcut.** Reusing a label prematurely yields $-45/2$ in an entry that must vanish. The [regression test](cases/atg/compose.py) reproduces that failure.

Run `python orchard.py verify atg` with Python 3.10+ for the finite calculations. Add `--full` to start from the path graph and cross-check the witness, diagram and recorded proof metadata. The separate Lean 4 project checks both central answers, the unassisted limit and two additional results. Sparse and multiple-label extensions have written proofs. Independent review of the problem translation and priority is still needed. The new module leaves the pilot sample of 100 papers and its ten primary comparisons unchanged.
