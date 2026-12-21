# 欧氏张量几何

[English](README.md) · [果园](../../README.zh-CN.md) · [中文证明](proof.zh-CN.md) · [17 页 PDF](paper.zh-CN.pdf) · [英文全文](proof.md) · [原文与查新](sources.zh-CN.md)

**图上有 10 个黑点，问题却有 15 个站点。** 把每条边当作一个站点，共端点的两条边就要付一次它们之间的距离。允许站点重合。把整体尺度固定后，这 30 笔距离加起来最多是多少？

[Tomar 第 50 页](https://hexagonmath.org/pdf/2612.00226v8#page=50)给出的分组值是 $64/3$。[Lepiarz 的局部界](https://hexagonmath.org/pdf/2612.02049v1#page=4)给出上界 $107/5$。还差 **$1/15$**。我们证明在归一化托勒密伪度量中上界恰为 **$64/3$**，而且恰好有 **100 个**带标号的最优距离矩阵。

![左侧两半共用 7 号边。圆形标记对应右侧 A，菱形对应 B，方形对应 C。](bridge.svg)

## 先读半张图

只看左半边和中间的 7 号边。按图中的形状，0 到 7 号依次为 `AABBACCC`。把它们放在右侧的三个点上。15 笔距离里，一笔为零，八笔是 $2/3$，六笔是 $8/9$，加起来是 **$32/3$**。这里采用托勒密不等式和[质量归一化](proof.zh-CN.md#problem)。

真正困难的是排除八个站点全放在不同位置时可能取得的更高分。[三个整数证书](certificates/)覆盖连续的 28 维距离空间。等号只出现在十种局部模板上。左右各有十种选择，且[质量约束强制跨桥对齐](proof.zh-CN.md#gluing)，所以是 $10\times10$。按图的对称性归并为六类。

## 还能得到什么

- [更多份共点](lean/Bouquet.lean)时，最优值为 $32m/3$，矩阵数为 $10^m$。两份时就是图中的桥图。
- [稳定性](lean/Stability.lean)说明总分若只差 $\Delta$，所有点对的距离都与某一个最优矩阵相差至多 $256\sqrt\Delta$。[连续反例](lean/Perturbation.lean)说明这个平方根次数不能提高。
- [张量推论](proof.zh-CN.md#tensor)在 Tomar 列出的 (H1)、(H3)、(H5)、(H6)、(H13) 下成立。桥图线图的图张量渐近秩为 $n^{64/3}$，其中 $n$ 是每条线的维数。无限域可省去 (H3)。几何上界使用 OpenAI 的测地延拓和非正曲率，张量下界另用矩形矩阵乘法。

## 怎样复核

在果园根目录使用 Python 3.10 或以上版本和标准库。

~~~sh
python orchard.py verify etg
python orchard.py verify etg --full
~~~

- 基本检查核对字节清单，[逐项展开 619 行](verify.py)，拒绝 15 个故意损坏的输入，[重建 Lean 见证](render_lean.py)，并[比对源文件与已有记录](audit.py)。
- 完整检查另行[插值并逆序做有理数消元](crosscheck.py)，[重算十顶点分类](small_orders.py)和[重画示意图](diagram.py)。可对照[预期输出](expected.txt)。这些命令都不会启动 Lean。
- 重新编译并重放证明，可在备有 elan 和 Git 的环境运行下列命令。首次取得依赖需要网络和额外磁盘空间。

~~~sh
cd cases/etg/lean
lake update
lake exe cache get
lake build
lake env lean --run ReplayProject.lean
~~~

| 审查内容 | 入口 |
|---|---|
| 非负行、分拆不等式、整数恒等式 | [Geometry](lean/Geometry.lean)、[Algebra](lean/Algebra.lean)、[Certificate](lean/Certificate.lean) |
| 取等和稳定性用的三个见证 | [0](lean/Cell0.lean)、[2](lean/Cell2.lean)、[3](lean/Cell3.lean) |
| 对称分区、任意实权重、取等与拼接 | [Transport](lean/Transport.lean)、[Local](lean/Local.lean)、[Ambient](lean/Ambient.lean)、[Gluing](lean/Gluing.lean) |
| 主定理和核验 | [Bouquet](lean/Bouquet.lean)、[19 个目标](lean/OrchardETG.lean)、[编译记录](checks/lean-check.txt)、[内核重放](checks/kernel-replay.txt) |

**从送审稿反查。** [排印源文件](proof.typ)直接读取证书的十进制文本，附录第 12–17 页印出全部 619 行。若另有 PyMuPDF（测试版本 1.26.7），运行 `python cases/etg/check_appendix.py` 可逐行对照，再用提取的数字在临时目录运行两套验算。PDF 页脚固定链接到本稿的[证明与数据版本](https://github.com/renellis-dev/orchard/tree/1c517d479d9ff7c24351ef95d952fb9bf1a1930e/cases/etg)。

**可选的发现实验。** 在装好数值软件的环境从根目录运行 `python cases/etg/discover.py`。用 Python 3.12.14、NumPy 2.3.5、SciPy 1.16.3、Clarabel 0.11.1 和 SymPy 1.14.0 重新得到三组相同权重。不同线性代数库可能改变数值搜索路径。程序只比较结果，不改证书。

**范围。** 2026 年 12 月 21 日的研究预印本。Lean 4.19.0 与 mathlib v4.19.0 检查实数距离命题，重放使用同一个内核。原图与代码的对应、六个轨道、外部谱论和先例另核。研究稿、程序与形式化由同一 AI 助手完成，仍需第三方审查。[署名和许可](../../NOTICE.md)。
