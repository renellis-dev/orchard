# Reproducing round 2 · 第二轮复核指南

[Round 2](README.md) · [中文总览与全部札记](README.zh-CN.md) · [Knowledge diffusion](../../diffusion/README.md) · [知识传播效率](../../diffusion/README.zh-CN.md)

Use the repository root as the working directory unless a block below changes it. Python 3.10+ with assertions enabled is required. Release checks used Python 3.12. No Python packages, solver, model account, online search or new data download are required for these three commands.

从仓库根目录运行，保留 Python 断言。发布复核用 Python 3.12。下列三条命令只用标准库。验算器在临时目录解压湿地证书和写入中间结果，退出时自动清理。完整 Python 检查需数分钟，建议留出约 300 MB 临时空间。

```sh
python orchard.py verify diffusion
python orchard.py verify round2
python orchard.py verify round2 --full
```

The first command checks the [event histories](../../diffusion/README.md). The short second command checks the numerical sample, primary classification summaries, finite section tables and derived star counts. The full command adds the blocks below. Files are hashed before the top-level runner invokes the fixed programs. Direct block commands skip that outer manifest check.

第一条独立重算传播记录。第二条是抽取部分步骤的快速复核。第三条包含下表各组，覆盖更多枚举、证书和敏感性结果。根入口先检查[文件指纹](../../evidence.sha256)。单独运行一组时用下列形式，参数可并列。单组直跑不执行根目录清单检查。

```sh
python -IB rounds/02/verify.py sample environment classification
python -IB rounds/02/verify.py wetland
python -IB rounds/02/verify.py load powers
```

| Block | What it recomputes · 实际重算 | Inputs and records |
| --- | --- | --- |
| `sample` | Cross-checks selected route, scheduling, regret, endpoint and screening calculations. 原始表中的数值、筛选分母与排程阈值。 | [Ledger](tables/screening.csv) · [Discovery](evidence/discovery) · [Feedback](evidence/feedback) |
| `environment` | Recounts the thirty-paper comparison and tests the numerical reconstructions. 环境选址的留出比较、逆推与反例。 | [Inputs](evidence/environment) · [Reports](results/environment) |
| `classification` | Checks frozen labels and rankings, paired bounds, example matrices, feasibility and finite tests. 遥感与再留出的排序、边界、反例和枚举。 | [Field](checks/classification/records/field) · [Holdout](checks/classification/records/transfer) |
| `lih`, `cube` | Rebuilds the support, tests structural claims, checks the small witnesses, repeated coverage and saved sweep counts. 支撑结构、临界子图、多重覆盖和已存穷举计数。 | [Inputs](../../cases/lih) · [Certificates](evidence/lih) · [Cube](results/cube) |
| `load`, `powers` | Reconstructs the load curve, full-core census, optimum counts and finite multi-copy checks. 负载曲线、满组分类、计数与拼接。 | [Inputs and logs](checks/lih) · [614 budgets](tables/lih-profile.csv) |
| `sections` | Checks finite inputs and local tables used by the section argument. 截面证明的局部表与原始输入。 | [Finite checks and Lean sources](checks/sections) |
| `beh2` | Tests coverage, specified cost models, support sizes, states and rounding bounds. 核验给定模型下的覆盖、代价、换态和舍入界。 | [Terms](evidence/kandala/terms.json) · [Results](results/kandala) |
| `wetland` | Checks original input tables, cuts, feasible sets, bounds, the 52-interval path and penalty certificates. 四张原表、整数证书、地图距离与罚分。 | [Inputs](../../cases/wetlands/data) · [Trees](evidence/yrd) · [Results](results/yrd) |
| `sky` | Reconciles the **derived** star lists, counts and matches. 原星表重算需按下文另取输入。 | [Derived groups](tables/sky-groups.csv) · [Memberships](tables/sky-members.csv) |

### Specific penalty query · 单独检验一组罚分

The arguments are target percent and three effective nonnegative penalty coefficients, in the original units. See [the definition](notes/03g.zh-CN.md). They are not raw SPF multipliers. 参数为目标百分比与三项有效罚分，支持精确分数。查询先核对该档边界，再代入所给数值。

```sh
python -IB rounds/02/verify.py --penalty 50 64000000 0 52000000
python -IB rounds/02/verify.py --penalty 60 64000000 0 52000000
```

### Catalogue replay · 从星表重建

The catalogue files remain with the providers. Print the exact URLs, expected filenames and recorded SHA-256 digests. Save the three files into one directory, without converting the TSVs through a spreadsheet. Replace `DIR` below with that path.

第一条仅列出固定查询与指纹，不访问网络。分别取得 [Hipparcos](checks/sky/data/nasa-source.json)、[历史成员表](checks/sky/data/published.json)和 [Gaia 参考表](checks/sky/data/gaia-source.json)，保存为 `nasa-main.tdat.gz`、`tablea1.tsv`、`gaia.tsv`。第二条从原始输入重算六组检验。

```sh
python -IB rounds/02/checks/sky/replay.py --sources
python -IB rounds/02/checks/sky/replay.py --inputs DIR
```

The NASA archive must match byte for byte. The [VizieR digest](checks/sky/inputs.py) ignores comment lines, blank lines and newline encoding only. If rows or order change, stop and compare versions. These commands do not recreate the authors’ original software. 星表重建验证的是指定模型及对照。文中另一些镜像检查只保留当时的[摘要](checks/sky/data/recheck.json)。

### Optional exhaustive sweep · 可选完整穷举

The [deletion proof](notes/01d.zh-CN.md) uses a computational lower bound. The standard suite checks the recorded sectors and witnesses. To regenerate the sectors from the [C# implementation](checks/core/lih15_second.cs) requires PowerShell 7.4+ with .NET 8 or later, in an environment that already permits the script. The [original run log and matching source digests](results/lih15/sweep-log.json) identify the earlier successful run.

```sh
python -IB rounds/02/verify.py sweep
```

完整穷举不在 `--full` 内。原包曾完整跑通，另附[原始输出](evidence/lih15/second-44.txt)。本次发布检查核对了代码和结果指纹，Windows 在网络路径上拒绝执行未签名的可选脚本。保留原有安全策略，未把旧日志计成本次全量重跑。

### Optional Lean replay · 形式证明的边界

Separate projects use Lean 4.19.0 and mathlib v4.19.0. With those dependencies available, use the following in **each** of `rounds/02/checks/sections` and `rounds/02/checks/classification/lean`. The first two commands can download dependencies. No compiled artifacts are bundled.

```sh
lake update
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The [section log](checks/sections/logs/replay.txt) records seven modules, 73 declarations and 32 selected results. The [classification log](checks/classification/records/field/lean/replay.txt) records eight modules, 89 declarations and 48 selected results. The historical classification source inventory also lists Check.lean and Dir.lean, two auxiliary files outside the eight replayed modules and this distribution. Python does not invoke Lean. The logs concern the stated lemmas, assumptions and finite examples. They do not cover the entire path from article transcription to scientific interpretation.

两个项目分别重放。发布包调整了分类项目的构建入口，使它涵盖全部八个模块。原有日志来自研究阶段的固定版本环境。截面项目验证通用引理，未把具体 LiH 图到任意份结论的全过程形式化。分类项目含两项界和最少 53 的具体命题。见[截面公理](checks/sections/logs/axioms.txt)及[分类公理](checks/classification/records/field/lean/axioms.txt)。

## Where the checks stop · 哪些事情尚未验证

* **Frozen versus later evidence.** [Selection](results/protocol.md), [follow-up](results/feedback/protocol.md), [ties](results/ties/protocol.md) and [later retries](checks/classification/records/transfer/retry-plan.md) remain separate. Local time records and hashes do not constitute external preregistration. 不能把补取、事后反例或后续定理计入原先命中率。
* **Reading versus computation.** Data include reported numbers, bibliographic metadata, decisions, source locations and computed witnesses. Original PDFs, full text, raw caption indexes and upstream archives are excluded. In particular, `blind.json` and `read.json` retain their original digests in the locks, with the two omissions explicit in the public checkers. 正文判读、原表转录和历史检索仍需他人复查。
* **Evidence versus search.** [Evidence](evidence) feeds the verifiers. [Results](results) includes supporting records and provenance, some from earlier explorations. [Digests](results/exploration-digests.json) identify exploratory programs outside this release. Several records refer to the original research layout. Direct reruns use the commands above. The paper-specific notes are in Chinese. 结论以各题写明的输入和假设为限。仓库没有重新发布求解器、原作者程序或第三方全文。
* **Independent review.** Multiple implementations by one assistant can agree while sharing a mistaken model. We welcome older references, failed reruns and counterexamples. [Contribute](../../CONTRIBUTING.md) · [Sources and licenses](../../NOTICE.md).
