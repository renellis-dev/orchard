# Bring a problem · 带一道题来

[English](README.md) · [简体中文](README.zh-CN.md)

The most useful contribution might be one sentence about a constraint everybody in your field takes for granted. **A proposed solution is optional.** You can also point out an earlier result, send a counterexample or independently reproduce a calculation.

[Open a public issue](https://github.com/renellis-dev/orchard/issues/new) in English or Chinese. Only share sources that can be made public. A DOI, table number and version are often enough. Keep private data, confidential manuscripts and redistribution-restricted materials out of issues and pull requests.

## Bring an earlier record

For [knowledge diffusion](diffusion/README.md), a dated application can stand on its own. Include the method and version, receiving task, source URL, page or function, public date and evidence of what actually ran. Label a mention, implementation, applied calculation and comparison separately. Record how you found it. Preserve a frozen search result alongside any later correction. Run `python orchard.py verify diffusion` if changing a ledger.

## A short problem card

Copy what you know. Mark the rest as unknown.

| Field | Example from the [cold-store case](cases/cold-chain/README.md) |
| --- | --- |
| Source and version | P021, Tables 1–3, Eq. 1 and §3.1, 2026 |
| Decision | Choose at most seven of the 20 eligible sites |
| Success measure and units | Litres within 3 km of at least one selected site |
| Easy-to-miss rule | A point reached by two sites counts once |
| Original baseline | ABCHNOR covers 16,597 L |
| Candidate connection | Weighted maximum coverage with a cardinality budget |
| Small test that could refute it | Swap H for E. If the score improves, check whether the code has counted only selected sites |
| Unresolved domain question | Would capacity constraints make some nominally covered demand unserviceable? |

For a correction, include the claim, commit, exact data row or line and expected result. For a replication, say whether you retyped the input, reran a checker or wrote a separate implementation. All three are useful.

### Adding a calculation

Keep source and license information alongside a minimal instance. Include the baseline, candidate, arithmetic or feasibility checks, and a known invalid example. Describe failures and the limits of the conclusion. Avoid executing downloaded research programs as part of verification. A small standalone script with no network access is easiest to review.

From the root, run `python orchard.py verify --full`. The core checks require Python 3.10+ with assertions enabled. If you intentionally change an evidence file, document why and update its line in [evidence.sha256](evidence.sha256). Keep the two historical pilot snapshots intact and place subsequent corrections in a separate record.

For an [arithmetic tensor geometry](cases/atg/README.md) replication, include the source page, Lean declaration and toolchain version. Say which of the Python checks, Lean build and kernel replay you ran. A mismatch between the published question and its formal statement is worth reporting even when every check succeeds.

## 中文说明

最有价值的贡献，可能是你所在学科里人人都默认、外行却总会漏掉的一条限制。**只带问题来也可以。** 更早的解、能推翻结论的反例和独立复算，都欢迎[开一条公开议题](https://github.com/renellis-dev/orchard/issues/new)。

公开区只放可以公开的内容。原文给 DOI、版本和表号就够了。请勿上传个人数据、保密稿件或无权再分发的材料。

### 提供一份更早的记录

[知识传播效率](diffusion/README.zh-CN.md)接受独立的历史证据。请给出方法与版本、目标任务、来源、页码或函数、公开日期、实际做过什么，以及你怎么找到的。提及、实现、实算和对照分别标注。保留原检索记录，更正另列。若改动事件表，请运行 `python orchard.py verify diffusion`。

### 一张问题卡

下面以[冷库题](cases/cold-chain/README.zh-CN.md)为例。知道哪项就填哪项，不清楚的写“未知”。

|要说清什么|示例|
|---|---|
|出处与版本|2026 年 P021，表 1–3、式 1 和第 3.1 节|
|能做什么决定|在 20 个地点中最多选 7 个|
|怎样算更好、单位是什么|离至少一个入选点不超过 3 公里的奶量，单位为升|
|最容易漏掉的限制|两个站都能覆盖的需求只能算一次|
|原方案|ABCHNOR 覆盖 16,597 升|
|可能借什么方法|有站数上限的加权最大覆盖|
|什么小例子能发现错配|把 H 换成 E，若分数变好，先查是否只数了入选点|
|还缺什么领域判断|如果冷库有容量限制，名义上覆盖的奶量是否都能接收？|

报错时请给出具体结论、提交版本、数据行或代码位置，以及你认为应该得到的结果。复核时请说明是重录数据、复跑现有程序，还是独立写了另一套程序。

提交新计算时，附上来源、许可、最小输入、原方案、候选解和验算办法，最好再带一个应被拒绝的例子。失败过程和适用边界也值得保留。优先提供离线、可单独运行的程序，避免验算时执行下载来的研究代码。

在根目录运行 `python orchard.py verify --full`。Python 最低为 3.10，请保留断言。若有意更改证据文件，说明原因并更新[校验清单](evidence.sha256)对应行。首轮的两份历史快照保留原样，后续更正单列。

复核[算术张量几何](cases/atg/README.zh-CN.md)时，请给出原文页码、Lean 定理名、工具链版本，并注明实际运行了 Python 检查、Lean 编译、内核重放中的哪几项。即使计算都通过，发现原题与形式化表述有出入也值得单独报告。
