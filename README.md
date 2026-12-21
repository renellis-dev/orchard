# Orchard · 果园

[简体中文](README.zh-CN.md) · [Research plan](docs/method.md) · [Pilot](pilot/README.md) · [Updates](CHANGELOG.md) · [Contribute a question](CONTRIBUTING.md)

**How long does it take a solution to find its problem?**

An ecologist draws the edge of a wetland reserve. A computer vision researcher separates an object from its background. Both pay for the pieces they keep and for the boundary they draw. Under the right conditions, the same graph cut can settle both questions. Finding those conditions is the hard part.

We call these opportunities *fallen fruit*. The idea has already ripened in one field. It can sit unnoticed in another for years, hidden behind different words, data formats and measures of success.

Orchard is an experiment in using AI to find these connections systematically. Our long-term goal is a research system that can read across fields, translate a problem into mathematics, try an existing method and hand a researcher **a claim they can check and a reason it might be wrong**.

**Today** we have a human-guided pilot, a deliberately simple keyword baseline and offline experiments. The search and judgment still need people. We welcome corrections, prior work and independent reruns.

**21 December · [Euclidean tensor geometry](cases/etg/README.md)**  Each side of a cubic bridge has ten optimal placements. How much freedom remains across the bridge? Every cross distance is forced. The normalized Ptolemaic maximum of its line graph is **64/3** with exactly **100 labelled optimizers**. The graph tensor application uses five external hypotheses. [See the graph](cases/etg/README.md#read-the-left-half-first) · [Proof](cases/etg/proof.md) · [Chinese PDF](cases/etg/paper.zh-CN.pdf) · [Verification](cases/etg/README.md#verification)

**21 December · [Arithmetic tensor geometry](cases/atg/README.md)**  How much can four people extract using only local linear maps? Three copies of the signed tensor give **4 × 4** independent labels, with **4 × 5** impossible. In the limit, every nonzero rational parameter gives **two bits per copy**. [See the sixteen block sums](cases/atg/README.md#what-can-three-copies-do) · [Read the proof](cases/atg/proof.md) · [Chinese PDF](cases/atg/paper.zh-CN.pdf) · [Check the formal statements](cases/atg/README.md#reproduce-the-checks)

## The first question is what counts

A dairy cooperative can place seven cold stores. Move one from **H** to **E** and the volume at the chosen locations rises by **905 litres**. Would the network serve more milk?

![Two cold-store plans with seven sites each. The swap increases on-site volume by 905 L and leaves four points unserved, losing 659 L of coverage.](assets/coverage.svg)

E was already within reach. Four collection points lose service, so the amount within 3 km **falls by 659 litres**. A perfectly good optimizer could have answered the wrong question. We kept the [failed proposal](cases/cold-chain/README.md) as a test for the next translator.

Try all 137,980 choices locally. Python 3.10+ is enough.

```sh
git clone https://github.com/renellis-dev/orchard.git
cd orchard
python orchard.py verify cold-chain
```

## What else can a translation reveal?

| Question | Borrowed idea | What we can check |
| --- | --- | --- |
| [How many measurement settings does one lithium hydride instance need?](cases/lih/README.md) | Graph coloring and a counting argument | The published construction uses 18 groups. Two partitions attain **17**, and [a counting argument](cases/lih/hand-proof.md) rules out 16. Fewer groups can still cost more samples. |
| [How large is the edge sum of a cubic bridge's line graph?](cases/etg/README.md) | Spectral geometry, quadratic mass tests and certificates | Closing a **1/15** gap also gives exact results for a family of graphs and [uniform stability](cases/etg/lean/Stability.lean). |
| [Can repeating an optimal three-copy protocol attain the limit?](cases/atg/README.md) | The square construction from arithmetic tensor geometry and interpolation | For the signed tensor, repeating the [optimal three-copy protocol](cases/atg/blocks.svg) gives **4/3 bits per copy**. Joint processing approaches **2 bits per copy**, even without external shared labels. |
| [How different can two optimal wetland maps be?](cases/wetlands/README.md) | Graph cuts from image segmentation | At the 10% target, two optimal maps differ by **237 planning units** in a reconstruction using the archived tables. The paper's 50% recommendation is outside this result. |
| [Which route improvements survive a fair comparison?](pilot/README.md) | Subset dynamic programming and route partitioning | Two published distance tables allow **156.3 → 148.0 km** and **51.1 → 49.7 km**. Field savings and priority remain open. |

The [pilot ledger](pilot/index.csv) includes 100 deliberately selected papers. We fixed ten primary comparisons before computing alternatives. The cold-store example was an extra check within the 100. The measurement, wetland and both tensor geometry studies are separate follow-ups. **These numbers cannot estimate a discovery rate.**

Use `python orchard.py list` to pick a subset or run `python orchard.py verify atg` and `python orchard.py verify etg --full` for the two tensor geometry studies. Run `python orchard.py verify --full` for all offline Python checks, including the second LiH checker, regeneration of three wetland certificates, the three-copy calculation from the path graph and independent interpolation of the bridge certificates. The [four-party](cases/atg/README.md#reproduce-the-checks) and [bridge](cases/etg/README.md#verification) Lean builds run separately. The [optional sampling analysis](cases/lih/diagnostic.py) uses NumPy.

## What we want to build

1. **Scout** for a concrete bottleneck with accessible inputs and a baseline.
2. **Translate** the domain terms into decisions, constraints, units and an objective. Find a small example where a tempting translation breaks.
3. **Match** that structure to methods in other fields. Look for earlier applications under other names.
4. **Test** the best comparable baseline and the proposed method on the same instance. Keep failures and ties.
5. **Challenge** the result with a separate checker, a search for prior work and a domain expert's judgment.

The next experiment is a [blind comparison under equal review budgets](docs/method.md). Can structural translation find more verifiable opportunities than keyword search? In the longer run we want to measure the delay between a method becoming usable and its first documented use in another field.

**Bring one problem.** A table, a definition of success and one constraint that outsiders tend to miss are enough to [start a discussion](CONTRIBUTING.md). A counterexample or an older reference can be just as valuable as a better score.

## Reuse

Original code is under [MIT](LICENSE). Original writing and diagrams are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). [Attribution and source terms](NOTICE.md) cover third-party inputs separately. Cite the [project](CITATION.cff), the commit used and the original study for each case.
