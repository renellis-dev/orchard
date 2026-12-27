# 算术张量几何

[English](README.md) · [果园](../../README.zh-CN.md) · [中文证明](proof.zh-CN.md) · [16 页 PDF](paper.zh-CN.pdf) · [英文全文](proof.md) · [原文与查新](sources.zh-CN.md)

## [12 月 28 日 · 算术张量几何与谱几何](2026-12-28/README.zh-CN.md)

[三页书与重叠张量](2026-12-28/spectral.zh-CN.md)给出 Tomar 第 10.1 问的肯定解答，并证明 Singh 重叠张量猜想在所有至少 18 方的偶数阶成立。[星形目标](2026-12-28/proof.zh-CN.md)给出 Eto 第 4.13 问的一类部分解，供给可以是任意非零有理张量。研究稿依赖所列文献，尚待独立复核。

[20 篇手稿](2026-12-28/README.zh-CN.md) · [217 页图解与全文](2026-12-28/volume.pdf) · [查新与边界](2026-12-28/review.zh-CN.md) · [形式证明](2026-12-28/lean/)

在根目录运行 `python orchard.py verify atg --full` 可同时复验两批有限计算。两批 Lean 各有编译入口。以下保留原研究。

## 12 月 21 日 · 四方提取

**四个人各拿到一串数字。** 甲、乙拿到同一个行号，丙、丁拿到同一个列号。行列组合会改变这一项的系数。四个人各自对手中的向量做有理线性变换，能否消去这些系数，同时保留尽可能多的行号和列号？

果园将 OpenAI [《Arithmetic tensor geometry》推论 4.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L736-L762)和[第 7.1 节的平方构造](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1870-L1908)，用在 Tokuhiro Eto [预印本 2612.04265v1](https://hexagonmath.org/2612.04265v1) 的两个问题上。这是独立于首轮抽样的数学研究。研究日期为 2026-12-21，尚未经同行评议。

## 三份恰好能得到多少？

先看[原文第 58 页](https://hexagonmath.org/pdf/2612.04265v1#page=58)的符号例子。单份只有位置 $(0,0)$ 的系数是 $-1$，其余都是 $+1$。三份叠在一起，行号和列号各有八种。设最后两组各自能保留 $M,N$ 种标签。能做到 $4\times5$ 吗？

**不能。最大乘积为 16，恰好由 $4\times4$ 达成。** 图中先把三位字按位取反，再按[构造表](witness.json)重排并乘上行列权重。左图的粗线把 64 个数分成 16 块。试着把右下角九个数相加，五个正、四个负，结果是 1。每块都一样。

![左图为带权的八阶 Walsh 矩阵。各组大小依次为 1、1、3、3。每个粗框内求和得到右侧四阶全一矩阵。](blocks.svg)

图给出可行解。上界要对**所有**局部有理矩阵成立。已有的秩界给出 $M+N\le9$。若想超过 16，只剩 $4\times5$ 和 $3\times6$ 及交换顺序的情形。我们证明在等号处一般矩阵一定能化成带权分组，再把两种可能都排除。[手算证明](proof.zh-CN.md#三份的上界)和 [Lean 定理](lean/Optimum.lean)分别给出细节。

## 份数增加时会怎样？

把单份的 $-1$ 换成任意非零有理数 $\kappa$。[原文第 36 页](https://hexagonmath.org/pdf/2612.04265v1#page=36)用 $\log_2(MN)/n$ 衡量每份输入提取了多少比特，允许直和份数 $J\le2^{\eta n}$，对可行值取上确界，再令 $\eta$ 从右趋于零。[第 61 页](https://hexagonmath.org/pdf/2612.04265v1#page=61)讨论这个极限能否达到 2。

**答案是 2。** 即使固定 $J=1$，对所有充分大的 $n$，也能让两边各保留 $n-o(n)$ 比特。三份最优值只给出每份 $4/3$ 比特，简单重复三份的最优方案无法达到极限。

关键是先把行号临时复制给第三人，让第三人消去本行的系数，再把共享标签回收。每轮要先用插值筛去不一致的标签。跳过这一步，原本应为零的某项会变成 $-45/2$。[复算程序](compose.py)保留了这个反例。

## 两层复核

在果园根目录用 Python 3.10+ 运行，无需联网或第三方库。

~~~sh
python orchard.py verify atg
python orchard.py verify atg --full
~~~

- 基本检查核对[证据清单](../../evidence.sha256)，运行[有限排除与反例](verify.py)、[多轮收缩](compose.py)、[区间计算](region.py)。[预期输出](expected.txt)列出三个程序的结果。
- `--full` 还从四比特路径图的原始系数出发，检查 4,096 个换基系数和 256 个输出，重算图中所有数字，核对分组与 Lean 源码、编译指纹和 12 个重放目标。[代码](crosscheck.py)使用整数，未调用前一套分组验证函数。
- 上述命令只运行 Python。要让 Lean 内核重新检查证明，安装 elan 和 Git 后，按下面的命令从果园根目录进入子项目。首次准备依赖需要联网和额外磁盘空间。

~~~sh
cd cases/atg/lean
lake update
lake exe cache get
lake build
lake env lean --run ReplayProject.lean
~~~

| 想核对什么 | 入口 |
|---|---|
| 四条腿各能读什么，正整数与极限的量词 | [Rate](lean/Rate.lean)、[Limit](lean/Limit.lean) 的 `eto_extraction_rate` |
| 不借标签，所有充分大的幂次 | [Unassisted](lean/Unassisted.lean)、[PureLimit](lean/PureLimit.lean) |
| 三份的精确最优值与两题的坐标对应 | [Optimum](lean/Optimum.lean)、[Bridge](lean/Bridge.lean) |
| 两条补充结论 | [逐项重排](lean/Relabel.lean)和[两种边配对之和的轨道](lean/Orbit.lean) |
| 既有检查记录 | [编译和公理表](checks/lean-check.txt)、[内核重放](checks/kernel-replay.txt) |

Lean 4.19.0 与 mathlib v4.19.0 的检查覆盖以上形式命题。重放使用同一个内核。一般稀疏矩阵的 $\log_2 s$ 结论、同时指定多组速率的熵区域和双误差比较仍是纸笔证明。详见[英文稿 §10](proof.md#10-verification-and-scope)。在本目录运行 `typst compile proof.typ` 可生成[中文排印稿](proof.typ)。核验版使用 Typst Python 包 0.15.2（PDF 元数据标为 0.15.1）、微软雅黑、Calibri 和 Libertinus Serif，替换字体可能改变分页。

原题与形式定义的对应、先例和优先权仍需独立审查。研究稿、程序与形式化由同一 AI 助手完成。这里的有理线性限制不估计物理实验成功概率。引用和复用见[项目说明](../../NOTICE.md)。
