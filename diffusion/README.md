# How efficiently does knowledge travel across fields?

[简体中文](README.zh-CN.md) · [Orchard](../README.md) · [Round 2](../rounds/02/README.md) · [Contribute an earlier source](../CONTRIBUTING.md)

A team of astronomers used Local Outlier Factor to screen galaxy spectra in [February 2009](https://arxiv.org/pdf/0902.4764v1#page=4). Their paper called the step *Sample Decrease* in its abstract. Our search for the algorithm in astronomy titles and abstracts first turned up a qualifying application in [June 2020](https://arxiv.org/pdf/2006.08238v1#page=9). The earlier paper was in the same database all along.

**That gap of 4,126 days belongs to the search.** How much of the apparent delay in the spread of an idea comes from the way we look for it?

Orchard studies that question as a research program in its own right. A dated implementation, a missed application or a change in what gets cited matters even if the algorithm never beats a baseline. This track produces event histories, bounds on dates and tests of how well we can observe transfers. The [discovery track](../rounds/02/README.md) produces checkable solutions and counterexamples. Each can give the other a better question.

## What we measure

Take a **method, a receiving field and a task**. Decide in advance which version of the method counts, which outputs demonstrate use and which records would disqualify a match. A mention, a working implementation, an application to data, a comparison and routine use are different events.

| Date | What would count as evidence? | What can go wrong? |
| --- | --- | --- |
| Method available, M | A sufficiently specified procedure, with its assumptions and version | An equivalent procedure may have another name |
| Target ready, P | The task, data, required precision and feasible computation coexist | An older problem statement may lack usable inputs |
| First actual use, U | A dated computation or deployment trace, when available | Private use can precede any publication |
| Earliest documented application located by search s, Dₛ | A dated source verified against the task definition, with page or code location | A search restricted to one language, venue or field can miss earlier evidence |

For an adoption study the proposed starting point is **R = max(M, P)**. We want to learn about **U − R**. If the evidence establishes R ≤ U ≤ Dₛ, the public record gives an upper bound Dₛ − R. Without that ordering we report the dates and the ambiguity. We keep date ranges, negative differences, failed searches and right-censored observations. We never convert a year label into a fictitious day.

A separate quantity is often easier to test. Hold the task definition fixed and change the search. **D₁ − D₂** measures how much the earliest located date moves. When D₂ is a verified earlier use, that difference is a lower bound on how much history the first search missed. We date the records we find. Their indexing dates can remain unknown.

## First measurements · 21–22 December 2026

### Astronomy · what a title misses

![The earliest qualifying astronomy applications found using two search fields. Six title dates are later, t-SNE ties and LOF has no title event through 2025.](astronomy.svg)

We specified eight algorithms in a [local protocol](data/astronomy/protocol.md) before retrieval. For 1990–2025, we accepted any arXiv category under `astro-ph`, including cross-listings. The title-or-abstract filter yielded **439 method–paper pairs across 388 papers**. The title filter yielded **41 across 39**. We reviewed up to the first six records per method and route in first-submission order, stopping at the first qualifying use. We checked the application in v1. A mention alone failed. The metadata snapshot can contain later revisions.

Among the seven pairs with two dates, the title-only search gave a **median date 1,133 days later**. Five of the 21 pairwise orderings reversed. The seven gaps were 0, 414, 538, 1,133, 1,456, 1,548 and 2,310 days. For LOF, 2,025 days elapsed from the broader hit through 31 December 2025 with no title event. We excluded that censored interval from the median. The 2009 paper above surfaced through a subsequent citation and full-text check. It stays outside the frozen comparison.

[Eight methods and source pages](data/astronomy.csv) · [Queries](data/astronomy/requests.json) · [Candidate decisions](data/astronomy/judgements.json) · [Date calculations](data/astronomy/clock-results.json) · [Detailed analysis in Chinese](../rounds/02/notes/11.zh-CN.md)

### Quantum measurement · an implementation before a comparison

Start with a [public table of measurement settings](https://arxiv.org/pdf/1704.05018v1#page=21) dated 17 April 2017. The task is to group Pauli terms that allow a common local measurement basis. We traced largest-first coloring of their conflict graph.

| Located record | Calendar days from the table | Evidence |
| --- | ---: | --- |
| 15 June 2018 | 424 | [ACQUA 0.1.0](https://github.com/qiskit-community/qiskit-aqua/releases/tag/0.1.0) includes an implementation and call path |
| 27 July 2018 | 466 | [Qiskit Aqua 0.2.0](https://pypi.org/project/qiskit-aqua/0.2.0/) provides a separately dated distribution |
| 7 July 2019 | 811 | [A preprint](https://arxiv.org/pdf/1907.03358v1#page=5) compares coloring methods on molecular instances |

The choice of endpoint moves the date by **387 days** between the release and the comparison. The public table is a reference point. It does not establish that this was the first solvable instance. The release alone cannot establish deployment or use on that particular table. The [30-event ledger](data/events.csv) retains a keyword false positive, simpler grouping rules and other comparisons as controls. [Release evidence](data/software/durations.json) · [Case history in Chinese](../rounds/02/notes/08.zh-CN.md)

### Forest mapping · which version travelled?

From [Cohen’s 1960 coefficient](https://doi.org/10.1177/001316446002000104), a [1983 journal article](https://www.asprs.org/wp-content/uploads/pers/1983journal/dec/1983_dec_1671-1678.pdf#page=5) is 23 calendar years away. An [earlier report](https://ntrs.nasa.gov/api/citations/19810020961/downloads/19810020961.pdf#page=28) already has four worked estimates in 1981. Its [program listing](https://ntrs.nasa.gov/api/citations/19810020961/downloads/19810020961.pdf#page=49) carries a 1979 revision date, which does not establish public access in 1979. A later revision changed one comparison while retaining the same four κ estimates. Code version and statistical assumptions are part of what spreads. [Six dated records](data/forestry.csv) · [Source trail in Chinese](../rounds/02/notes/13.zh-CN.md)

## Reproduce or challenge a date

From the repository root with Python 3.10 or later, run

```sh
python orchard.py verify diffusion
```

This verifies hashes, recomputes the event dates, ordering changes and release intervals, checks the bilingual tables and regenerates the two plots in memory. The public [metadata projection](data/astronomy/indexed-fields.json) contains identifiers, timestamps, categories, field matches and limited title metadata. It omits the original abstracts. To recheck the projection from the **original 17 archived Atom responses**, run `python -IB diffusion/astronomy.py --atom-dir DIR`. The [original search script](data/astronomy/search.py.txt) and [request digests](data/astronomy/requests.json) document what was retrieved. Live responses may change. The offline checker cannot repeat the human reading of the papers, establish historical priority or reconstruct private adoption.

**Our next test** will compare name searches with searches using steps, equations and citations on a fresh set of tasks, with equal full-text reading budgets and separate adjudication. We will report the fraction of verified earlier uses, days recovered, unresolved cases and reading cost. The cases above were selected deliberately. They cannot estimate average adoption time across science.

An earlier record is a result. Please give the source, version, public date, page or function and the evidence that the same operation was performed. We will keep the original search result alongside the correction. See [source terms](../NOTICE.md).
