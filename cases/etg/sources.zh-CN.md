# 欧氏张量几何的原文、选题和边界

[中文首页](README.zh-CN.md) · [中文证明](proof.zh-CN.md) · [English manuscript](proof.md)

研究和定向检索日期为 2026 年 12 月 21 日。下列材料按实际核对的版本列出。若相同编号的新版本改写了定理，用所列版本定位。

## OpenAI 的论文实际给了什么

读的是 2026 年 11 月 24 日版 [*Euclidean geometry in the asymptotic spectrum of tensors*](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026)。这篇文章里有两条方向不同的论证，对图张量各有用处。

- [定理 1.1](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex#L39-L61)回答给定希尔伯特空间点集时能构造怎样的价格。二元线按长度计价，共享标签按其凸包的平均宽度计价。三点的平均宽度是半周长。我们例子里半周长为 $10/9$，直接取这个平面的谱点会引入一个归一化因子。
- [第 2 节、推论 3.4](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex#L584-L591)与[定理 4.3](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/curvature.tex#L170-L182)反过来问，任意谱点能给出哪些距离？对数把乘法性变成价格相加。合并零距离站点，保持已有价格添加测地线。第 4.1 节的交叉恒等式约束对偶范数的平行四边形关系，迫使范数平面来自内积。再由测地线的局部放大得到 CAT(0) 的平方中点不等式。一般谱空间仍可能有曲率。上界需要覆盖所有这些空间。
- 从 CAT(0) 到托勒密不等式还用到 [Foertsch、Lytchak 与 Schroeder](https://arxiv.org/abs/0705.1042)。从谱点到质量不等式还用到 [Huanyi Zhou](https://arxiv.org/abs/2610.34273) 的结果，本文按 Tomar 第 8.1 节、附录 C 的归一化与域条件使用。仅仅满足托勒密不等式不能代替质量条件。

**关键区分。** 谱空间的几何约束提供上界。画出取等的平面点，只能直接得到几何极值。图张量下界从分组后剩下的矩形矩阵乘法张量取得。具体使用 Tomar 的 (H13) 下界。OpenAI [矩形指数公式的实现](https://github.com/openai/math/blob/3344da5/lean/OAI/LinearAlgebra/SpectralBooks/ExactExponent.lean#L50-L61)和[范围说明](https://github.com/openai/math/blob/3344da5/lean/docs/107.md)可用来核对公式。代码中的 formalOmega 是算术程序的指数，论文在连接到渐近秩处明确沿用 [Tomar 第 32 页的 (H13)](https://hexagonmath.org/pdf/2612.00226v8#page=32)，并未在本模块中重证这种对应或重编译 OpenAI 的仓库。

## 为什么是这张桥图

| 资料 | 核对内容 | 本文的处理 |
|---|---|---|
| Tejasvi Singh Tomar，[v8 第 31–33 页](https://hexagonmath.org/pdf/2612.00226v8#page=31)、[第 50 页](https://hexagonmath.org/pdf/2612.00226v8#page=50)、[第 83 页](https://hexagonmath.org/pdf/2612.00226v8#page=83) | 图张量的谱对偶、五项条件、这张图的 $64/3$ 分组值及公开问题。对照 [v7 第 72 页](https://hexagonmath.org/pdf/2612.00226v7#page=72) | 选择他点名的非 Petersen 十顶点例子。此前已知的分组值归于原文 |
| Przemysław Lepiarz，[2612.02049v1 §4](https://hexagonmath.org/pdf/2612.02049v1#page=3) | 桥两侧的奇偶障碍、五组三元组、每侧 $107/10$ 的证书、十顶点分类 | 沿用编号，改求每侧精确值与全部取等情形。用完全匹配另算分类 |
| Justin Bronder，[2612.03183v1 第 1、7–10 页](https://hexagonmath.org/pdf/2612.03183v1#page=7) | Petersen 图的 $64/3$、150 个最优矩阵、分拆不等式、分区和正定余项 | 复用方法。这里有 8 个局部站点、10 个模板、3 个区域。跨桥相容性须另证 |
| Mack Grenfell，[2612.03155v1](https://hexagonmath.org/pdf/2612.03155v1) 与 Lepiarz 的 [2612.01641v3](https://hexagonmath.org/pdf/2612.01641v3)、[2612.02049v2](https://hexagonmath.org/pdf/2612.02049v2)、[2612.03802v1](https://hexagonmath.org/pdf/2612.03802v1) | 三角形分解、三正则线图极限缺口、分数障碍打包 | 区分固定图的精确值与全图族的极限或统一下界。特别是五组三角形上的 $7/12$ 缺口严格大于通用 $11/20$ |

另一条候选路线是 Giulio Chessa 的 [*The price of a hidden permutation* v2](https://hexagonmath.org/pdf/2612.02196v2)。对照 [v3](https://hexagonmath.org/pdf/2612.02196v3) 与 [v4](https://hexagonmath.org/pdf/2612.02196v4) 后，其中平面情形的支撑线论证等已有更新，未将它算作本次结果。

## 送审时请特别核对

1. 原问题中的站点是原图的边。局部 15 个目标坐标和全部 28 个自由坐标是否都翻译正确？交叉距离是否只由同一组真实约束推出？
2. 质量分拆、最近中心覆盖、严格正乘子、整数位编码和稳定性误差的放大因子是否有遗漏？
3. 外部谱定理、矩形渐近秩公式及其域条件是否准确适用于这里的图张量？欢迎提供相同图、等价表述或更早解决的出处。

截至检索日期，核对了上述版本以及以 Ptolemaic、cubic line graph、bridge、Petersen、64/3、graph tensor 等为线索的公开资料，未找到这张桥图同样的精确上界及取等分类。该检索有遗漏和更新滞后的可能。研究稿不主张优先权已经独立确认。项目自身的数值搜索、形式化和复查由同一 AI 助手完成。
