# Orchard · 果园

[简体中文](README.zh-CN.md) · [Cross-disciplinary discovery](rounds/03/README.md) · [Knowledge diffusion](diffusion/README.md) · [Research design](docs/method.md) · [Pilot](pilot/README.md) · [Updates](CHANGELOG.md) · [Contribute](CONTRIBUTING.md)

**How long does it take a solution to find its problem?**

An ecologist draws the edge of a wetland reserve. A computer vision researcher separates an object from its background. Both pay for the pieces they keep and for the boundary they draw. Under the right conditions, the same graph cut can settle both questions. Finding those conditions is the hard part.

We call these opportunities *fallen fruit*. The idea has already ripened in one field. It can sit unnoticed in another for years, hidden behind different words, data formats and measures of success.

Orchard is an experiment in using AI to find these connections systematically. Our long-term goal is a research system that can read across fields, translate a problem into mathematics, try an existing method and hand a researcher **a claim they can check and a reason it might be wrong**.

## Two research programs

**[Cross-disciplinary discovery](rounds/03/README.md)** asks where a mature tool from one field can change a result in another. We work with the original inputs, objectives and constraints, produce a solution, bound or counterexample, then test our search rules on fresh samples.

**[The efficiency of knowledge diffusion](diffusion/README.md)** asks how long adoption takes once a method is available and the receiving field is ready. We reconstruct histories of use, publication and visibility. An earlier working program or a missed application can be a finding in its own right, even when no algorithm improves a baseline.

The two programs can meet in one paper. Tracing DBSCAN into astronomy led us to a [2008 star catalogue](rounds/02/notes/11b.zh-CN.md). That suggested a new question. Can the published memberships of 406 stars tell us which distance the authors used?

## 28 December 2026 · Round 3

**How many positions cover an entire game in one move?** Four tokens on the complete bipartite graph K₂,₉ have 330 possible positions. Two preprints give an upper bound of 46. We found [45 positions](rounds/03/evidence/10.json) and a [finite argument ruling out 44](rounds/03/notes/10.zh-CN.md). Checking coverage is easy. Rewriting the lower-bound search would be a valuable independent test.

* **[Baseball scheduling](rounds/03/notes/02.zh-CN.md)** shows how one rule changes the answer. Keep each team's home dates fixed. Allowing the same host and visitor in consecutive series gives a minimum distance standard deviation of 0.0992 km. Forbidding those repeats gives 62.3711 km. Both exclusions rely on CP-SAT.
* **[Magic figures](rounds/03/notes/03.zh-CN.md)** already had an order-six count. We asked how many cells identify any of the 154,656 oriented figures. Eight fixed cells suffice and are necessary. If each question depends on earlier answers, five are optimal in the worst case.
* **[No three in line](rounds/03/notes/08.zh-CN.md)** resisted the attempt to place 75 points. The search excludes every alternative set of at least 74 points that keeps 62 or more points from the reference set.

These ten deliberately selected attempts include changed objectives and prior work. They have no independent peer review and give no estimate of a discovery rate.

[Ten attempts](rounds/03/README.md) · [Case ledger](rounds/03/evidence/attempts.csv) · [Offline notebook in Chinese](rounds/03/notebook.zh-CN.html) · [Verification guide](rounds/03/verification.md)

## 22 December 2026 · Round 2

### What can we solve?

* **[Lithium hydride](rounds/02/README.md#lithium-hydride)** still needs 17 groups after any deletion of up to 15 of its 630 terms. One specific deletion of 16 terms allows 16 groups. A [three-copy construction](rounds/02/notes/01n.zh-CN.md) uses 4,912 groups, one fewer than separate composition. [Priority on this instance](rounds/02/notes/02.zh-CN.md) remains open.
* **[Yellow River Delta](rounds/02/README.md#yellow-river-delta)** has one optimal map under three hard 50% targets and boundary weight 10. Allow each plan to cost 0.1% more and the maximum distance between two plans lies between 574 and 591 units. This leaves the paper’s ranking of ecosystem values across targets open.
* **[Testing discovery](rounds/02/README.md#testing-the-search-on-new-material)** yielded 27 checkable papers among 35 selected from 200. Both conservative numerical gains came from one delivery batch. In a [separate 240-paper holdout](rounds/02/tables/holdout.csv), two rules selected the same 12 papers. None crossed the preset conflict threshold in the primary pass. We report later retrievals separately.

[Round 2 overview](rounds/02/README.md) · [Screening ledger](rounds/02/tables/screening.csv) · [58 technical notes in Chinese](rounds/02/README.zh-CN.md#全部札记) · [Verification guide](rounds/02/verification.md)

### How much history can a search miss?

![Eight methods in astronomy. In seven paired searches, the median title date was 1,133 days later. LOF has no qualifying title by the cutoff.](diffusion/astronomy.svg)

Across seven methods, the earliest astronomy application found by searching titles alone was **a median of 1,133 days later** than the one found by searching both titles and abstracts. For an eighth, Local Outlier Factor, we found no qualifying title through 2025. Following citations into the full text uncovered a [2009 application](https://arxiv.org/pdf/0902.4764v1#page=4), 4,126 days before the [record found via abstracts](https://arxiv.org/pdf/2006.08238v1#page=9). These gaps measure missed history. They cannot estimate average adoption time across science.

[How we measure diffusion](diffusion/README.md) · [Eight astronomy methods](diffusion/data/astronomy.csv) · [30 events and controls in quantum measurement](diffusion/data/events.csv) · [Early mapping programs](diffusion/data/forestry.csv)

## Check the work

With Python 3.10+ and assertions enabled, these checks run offline after cloning.

```sh
git clone https://github.com/renellis-dev/orchard.git
cd orchard
python orchard.py verify diffusion
python orchard.py verify round2
python orchard.py verify round3
python orchard.py verify cold-chain
```

`python orchard.py list` lists the checks. Use `python orchard.py verify round2 --full` for the complete second-round Python suite or `python orchard.py verify --full` for the standard-library checks across rounds. See the [Round 2 guide](rounds/02/verification.md) for catalogue inputs and Lean replay, and the [Round 3 guide](rounds/03/verification.md) for solver checks and additional enumerations. Both rounds include an offline Chinese notebook. Open `notebook.zh-CN.html` in the respective round folder.

## What counts as a better answer?

A dairy cooperative can place seven cold stores. Move one from **H** to **E** and the volume at the chosen locations rises by **905 litres**. Would the network serve more milk?

![Two cold-store plans with seven sites each. The swap increases on-site volume by 905 L and leaves four points unserved, losing 659 L of coverage.](assets/coverage.svg)

E was already within reach. Four collection points lose service, so the amount within 3 km **falls by 659 litres**. A perfectly good optimizer could have answered the wrong question. We kept the [failed proposal](cases/cold-chain/README.md) as a test for the next translator.

The `cold-chain` command above tries all 137,980 choices.

## What else can a translation reveal?

| Question | Borrowed idea | What we can check |
| --- | --- | --- |
| [How many measurement settings does one lithium hydride instance need?](cases/lih/README.md) | Graph coloring and a counting argument | The published construction uses 18 groups. Two partitions attain **17**, and [a counting argument](cases/lih/hand-proof.md) rules out 16. Fewer groups can still cost more samples. |
| [How large is the edge sum of a cubic bridge's line graph?](cases/etg/README.md) | Spectral geometry, quadratic mass tests and certificates | Closing a **1/15** gap also gives exact results for a family of graphs and [uniform stability](cases/etg/lean/Stability.lean). |
| [Can repeating an optimal three-copy protocol attain the limit?](cases/atg/README.md) | The square construction from arithmetic tensor geometry and interpolation | For the signed tensor, repeating the [optimal three-copy protocol](cases/atg/blocks.svg) gives **4/3 bits per copy**. Joint processing approaches **2 bits per copy**, even without external shared labels. |
| [How different can two optimal wetland maps be?](cases/wetlands/README.md) | Graph cuts from image segmentation | At the 10% target, two optimal maps differ by **237 planning units** in a reconstruction using the archived tables. The paper's 50% recommendation is outside this result. |
| [Which route improvements survive a fair comparison?](pilot/README.md) | Subset dynamic programming and route partitioning | Two published distance tables allow **156.3 → 148.0 km** and **51.1 → 49.7 km**. Field savings and priority remain open. |

The [pilot ledger](pilot/index.csv) includes 100 deliberately selected papers. We fixed ten primary comparisons before computing alternatives. The cold-store example was an extra check within the 100. The measurement, wetland and both tensor geometry studies are separate follow-ups. **These numbers cannot estimate a discovery rate.**

### Two studies in tensor geometry

**28 December · [Arithmetic and spectral geometry](cases/atg/2026-12-28/README.md)**  How expensive is a shared label on a three-page book? The [two-end proof](cases/atg/2026-12-28/book.md) gives a uniform margin above Tomar's target. The [overlapping tensor bound](cases/atg/2026-12-28/overlap.md) is sharp for every even order at least 18. [Rational star targets](cases/atg/2026-12-28/stars.md) give a partial answer to Eto's comparison question. These drafts await independent review. [Verification](cases/atg/2026-12-28/README.md#verify-the-claims)

**21 December · [Euclidean tensor geometry](cases/etg/README.md)**  Each side of a cubic bridge has ten optimal placements. How much freedom remains across the bridge? Every cross distance is forced. The normalized Ptolemaic maximum of its line graph is **64/3** with exactly **100 labelled optimizers**. The graph tensor application uses five external hypotheses. [See the graph](cases/etg/README.md#read-the-left-half-first) · [Proof](cases/etg/proof.md) · [Chinese PDF](cases/etg/paper.zh-CN.pdf) · [Verification](cases/etg/README.md#verification)

**21 December · [Arithmetic tensor geometry](cases/atg/README.md)**  How much can four people extract using only local linear maps? Three copies of the signed tensor give **4 × 4** independent labels, with **4 × 5** impossible. In the limit, every nonzero rational parameter gives **two bits per copy**. [See the sixteen block sums](cases/atg/README.md#what-can-three-copies-do) · [Read the proof](cases/atg/proof.md) · [Chinese PDF](cases/atg/paper.zh-CN.pdf) · [Check the formal statements](cases/atg/README.md#reproduce-the-checks)

Run `python orchard.py verify atg` or `python orchard.py verify etg --full` for the finite checks. The [four-party](cases/atg/README.md#reproduce-the-checks) and [bridge](cases/etg/README.md#verification) Lean builds run separately. The [optional sampling analysis](cases/lih/diagnostic.py) uses NumPy.

## What we want to build

1. **Scout** for a concrete bottleneck with accessible inputs and a baseline.
2. **Translate** the domain terms into decisions, constraints, units and an objective. Find a small example where a tempting translation breaks.
3. **Match** that structure to methods in other fields. Look for earlier applications under other names.
4. **Test** the best comparable baseline and the proposed method on the same instance. Keep failures and ties.
5. **Challenge** the result with a separate checker, a search for prior work and a domain expert's judgment.

The inner loop solves one problem. The outer loop uses missed cases, false positives and failed experiments to change the next search. Round 2 compared rules with equal numbers of review slots. One assistant still designed, judged and checked the studies. Our next test is an [independent blind comparison under equal reading budgets](docs/method.md), tracking checkable claims, comparable gains and new research questions separately.

**Bring one problem.** A table, a definition of success and one constraint that outsiders tend to miss are enough to [start a discussion](CONTRIBUTING.md). A counterexample or an older reference can be just as valuable as a better score.

## Reuse

Original code is under [MIT](LICENSE). Original writing and diagrams are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Attribution and source terms](NOTICE.md) cover third-party inputs separately. Cite the [project](CITATION.cff), the commit used and the original study for each case.
