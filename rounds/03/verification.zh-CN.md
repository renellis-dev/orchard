# 如何复核这十题

[果园第三轮](README.zh-CN.md)　·　[English](verification.md)　·　2026-12-28　·　[选题和版本](search.zh-CN.md)　·　[标准检查输出](evidence/standard.log)　·　[长检结果](evidence/extended.log)

请先克隆仓库，或从 GitHub 下载仓库并解压。下列命令均在仓库根目录运行。离线网页内嵌了十题正文与交互所需的数据。程序输出的 PASS 仅指指定计算通过。它不证明原文转录无误、一般定理已经形式化或结果享有优先权。

## 第一层　检查表、证书与有限推理

使用 Python 3.10 或更高版本的标准库。不要加 -O 或 -OO，这会关闭断言。从总入口运行会先核对文件摘要，再核对分区清单的编号、重合数、十篇主文献、账本和检索批次。也可以直接运行本轮验证器，跳过摘要，单题编号可写 2 或 02。

```text
python orchard.py verify round3
python orchard.py verify round3 --full
python -B rounds/03/verify.py 1 2 4 7
python -B rounds/03/verify.py 3 9 10
```

在 Windows 的 Python 3.12.14 上，标准检查约四十秒。用时随机器而异。无需访问原文 PDF 或调用求解器。加上 `--full` 会对临时副本做[八项破坏测试](checks/negative.py)，另验无效题号，再[从公开输入重建网页](viewer/build.py)并逐字节比对。下两层需要额外软件，各自单独运行。

| 题 | 默认会重做 | 另外要查 |
|---|---|---|
| [01](notes/01.zh-CN.md) | 540 个覆盖格、全部最少修复、路径及四个界所用的逐对不等式 | 对着表 II 核对转录，读路径度数论证 |
| [02](notes/02.zh-CN.md) | 重建赛历，核对 CSV、全部旅程、假设修正、配额延伸、两个单队下界 | 排除里程更优方案见第二层 |
| [03](notes/03.zh-CN.md) | 从 14,792 组势展开全部图，逐面验算，比较摘要，重算两种提示上下界 | 漏解检查另跑两个 C# 遍历 |
| [04](notes/04.zh-CN.md) | 13,740 个开局组合、11 个尾局情形和容量式抽查 | 检查 n 任意大时的证明及持久规则 |
| [05](notes/05.zh-CN.md) | n=2 到百万的整数交叉检查、命中数及小例 | 几何输入、等分布与极限论证 |
| [06](notes/06.zh-CN.md) | 精确重建射线、675 组基、147 组解及 147 份删除赋值 | 读 149 的秩反证和临界定义 |
| [07](notes/07.zh-CN.md) | 121 个偶边矩形、四个增点实例的完整和集与邻接数 | 读非存在和唯一性归纳 |
| [08](notes/08.zh-CN.md) | 4,429 条直线、对称像、至多删八点时的改进障碍 | 12 层等规模替换排除另跑 C# |
| [09](notes/09.zh-CN.md) | 规范六色词、三点截面、24 个周期及七色模板、接缝 | 读区间延伸到所有 n 的推理 |
| [10](notes/10.zh-CN.md) | 330 个顶点的覆盖和整个排除 44 的有限搜索 | 八点引理可再跑 C# 标量程序 |

## 第二层　重做排程的最优性检查

只在这一层需要额外的 Python 依赖。实测 OR-Tools 9.14.6206。使用已有此库的解释器，或在独立环境安装相同版本。其余检查不依赖 OR-Tools。脚本不提交网络请求。

```text
python -B rounds/03/checks/sports_A.py
python -B rounds/03/checks/sports_B.py
```

A 逐个检查 301 个可能优于 J=63 的窗口，10 个因强制配对矛盾被排除，291 个不可行。B 在禁止同主场连续交手后，重算单队边界，再排除 J≤24,896,998。[A 运行记录](evidence/02-exactA.log) · [B 先求最优](evidence/02-exactB.log) · [B 再判不可行](evidence/02-recheckB.log)。

A 默认每个窗口最多 90 秒，B 全题最多 240 秒。机器偏慢可以用 `python -B rounds/03/checks/sports_A.py 63 600` 和 `python -B rounds/03/checks/sports_B.py 900`。UNKNOWN、只有可行解、运行中断或断言失败都不能支持排除。B 的两个过程使用同一个求解器。没有可供其他证明内核直接检查的 SAT 证明轨迹。

## 第三层　穷尽与第二实现

用 PowerShell 7.3 或更高版本、.NET 7 或更高版本。这里实测 PowerShell 7.7.0 和 .NET 11.0。脚本通过 Add-Type 在当前进程中编译本目录提供的 C#，不下载软件。每次新建一个带随机名的系统临时目录，打印并保留路径，便于逐项核查。03 可指定并行线程数。08 单线程，最后一层慢得多。合并重放可能需要几十分钟。

```text
pwsh -NoProfile -File ./rounds/03/checks/full.ps1 -Threads 4 -Python python
pwsh -NoProfile -File ./rounds/03/checks/full.ps1 -Case 3 -Threads 4 -Python python
pwsh -NoProfile -File ./rounds/03/checks/full.ps1 -Case 8 -Python python
pwsh -NoProfile -File ./rounds/03/checks/full.ps1 -Case 10 -Python python
```

第一行已包含下面三项。若 Python 不在 PATH 中，把末尾 python 换成解释器完整路径。只需标准库。

- [Count.cs](checks/Count.cs) 和 [Recensus.cs](checks/Recensus.cs) 各遍历六阶幻图的 256 组归一化角值。[check_full.py](checks/check_full.py) 核对逐组计数、第一套遍历的总节点数和第二套遍历的见证多重集合。与作者的外部笔记本比对时只读显示结果，仅引用原文件。默认验证会从本轮势表重算摘要。
- [Trade.cs](checks/Trade.cs) 逐一重跑 1 到 12 点的交换，核对每层到访数和是否成功。先运行标准第 08 题可独立重建输入直线。
- [Turan8.cs](checks/Turan8.cs) 重新求得八点引理最小值 39。完整的九点排除包含在 [token45.py](checks/token45.py)，由第一层调用。

## 交互札记

使用 Python 标准库就能从正文、证据和界面源码重建网页。下面第一行只比对，第二行会覆盖本轮 HTML。03 的交互数据从 14,792 组势直接推得，重建时逐项比对完整的 154,656 张定向幻图。离线阅读无须安装 Python。单独保存的附件要保留原有相对路径，建议直接使用完整仓库。

```sh
python -B rounds/03/viewer/build.py --check
python -B rounds/03/viewer/build.py
```

## 复核的最后一步

[校验表](../../evidence.sha256) 覆盖本轮札记、脚本、证据和网页，每行记录一个 SHA-256 和相对仓库根目录的路径。它能发现意外变化，没有外部签名。优先核原文中容易看错的地方，包括 01 两行数字、02 场馆方向和首尾行程、04 旧揭示的资格、06 所选基的临界性、09 四点路径是否允许有弦，以及 10 的两个小侧顶点。

重新运行同一程序、同一助手另写程序、外部已有资料比对和独立研究者复核是不同的证据。本轮没有发生最后一种。
