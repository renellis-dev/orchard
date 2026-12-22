# Round 2 · What counts as a discovery?

[简体中文 and all 58 notes](README.zh-CN.md) · [Orchard](../../README.md) · [Knowledge diffusion](../../diffusion/README.md) · [Verification guide](verification.md) · [Offline notebook in Chinese](notebook.zh-CN.html)

**21–22 December 2026.** One result changed how we select papers. In a set of 426 mapping studies, searching for κ by name filled all 24 review slots with papers reporting the statistic. Only nine gave us a table we could recompute. A rule that also looked at table structure found 22 such papers. Two particularly informative questions came from outside all three shortlists.

A search can be good at finding mentions, weaker at finding evidence and still miss the best questions. We now score three outcomes separately. Can we check a claim? Can we improve a result on the same terms? Can we derive a new question with a definite answer?

## Testing the search on new material

| Study | What happened | What changes the interpretation |
| --- | --- | --- |
| [Four batches, 200 records](tables/screening.csv) | 27 of 35 selected papers and 4 of 12 sampled rejects supported a check. Keywords found 15 of 16, structural clues 11 of 16, with overlap. | The strict numerical gains were in one delivery batch. Nine extra reviews addressed ties. Another 144 records were left unassessed. [Design](results/protocol.md) · [Analysis](notes/07.zh-CN.md) |
| [Environmental siting, 30 papers](tables/environment.csv) | The table rule scored 9/9 against 8/9 for words. | Reading an image table brought both to 9/9. The medium affected the measured advantage. [Cases](notes/10.zh-CN.md) · [Labels](evidence/environment/labels.json) |
| [Mapping, 426 papers](tables/maps.csv) | With 24 slots each, structure yielded 22 papers with recomputable tables, a κ search nine. | This measures access to counts. The structural rule also used words. [80 tables](tables/map-counts.csv) · [Protocol](checks/classification/records/field/protocol.md) |
| [Fresh holdout, 240 papers](tables/holdout.csv) | In the primary pass, 225 texts were available. The arithmetic alert and structural rule chose the same 12 papers. None crossed the preset conflict threshold. | A separate retry recovered 14 texts and exposed one hit after reranking. We keep the original null result. [11 tables](tables/holdout-counts.csv) · [Decision record](notes/14.zh-CN.md) |

These are different sampling frames, endpoints and access conditions. We do not pool their denominators. Some labels were assigned with rank and rule hidden. The same assistant designed and checked the work. A blind comparison between independent research teams remains open.

**Two route improvements survived the conservative test.** The [coffee instance](evidence/discovery/N044.json) goes from 121.4 to 118.8 km. The [five-vehicle instance](evidence/discovery/N069.json) goes from 1,074 to 1,054 km while avoiding disputed edges. Both are calculations on published inputs. Field savings and priority remain open. A [third route](evidence/feedback/V017.json) depends on endpoint conventions. The [case register](notes/07b.zh-CN.md) keeps these distinctions.

## What deeper work found

### Lithium hydride

**How much of the instance forces 17 groups?**

On the fixed [630-term Jordan–Wigner support](../../cases/lih/README.md), [Table 6 of the comparison paper](https://arxiv.org/pdf/2607.16869v2#page=18) reports an 18-group construction and an integer lower bound of 16. Orchard has a 17-group partition and a proof excluding 16. The [prior-work search](notes/02.zh-CN.md) found related methods and constructions. It leaves priority on this exact input and independent review of the extensions open.

* **Robustness.** Every deletion of at most 15 terms still needs 17 groups. One deletion of 16 terms admits 16 groups. The [proof](notes/01d.zh-CN.md) uses an exhaustive step with a [separate rerun option](verification.md). A [76-vertex induced witness](notes/01f.zh-CN.md) is vertex-critical. Its minimum possible size is unknown.
* **Load.** With 17, 18, 19 or 20 groups, the smallest possible largest group has 42, 37, 34 or 32 terms, respectively. [All 614 budgets](tables/lih-profile.csv) · [Partitions](tables/lih-17.csv) · [Enumeration](checks/lih/logs/count42.json).
* **Repeated coverage.** Requiring every term in at least b groups takes exactly 16b slots for b ≥ 2. [Argument](notes/01g.zh-CN.md).
* **Different registers.** A [three-copy construction](notes/01n.zh-CN.md) uses 4,912 rectangles instead of 17³ = 4,913, covering 250,047,000 ordered inputs. The [all-n construction](notes/01p.zh-CN.md) gives an upper bound $2\cdot16^n-14^n$. A [section argument](notes/01j.zh-CN.md) gives $16^n+\lceil16^n/128\rceil$ as a lower bound even when anticommutations can cancel across registers. The exact two-copy optimum remains open. These are grouping statements. Hardware cost depends on the estimator, state and implementation.

### Yellow River Delta

**One optimum, many near-optima.**

We used the [archived tables](../../cases/wetlands/data) with 3,813 mandatory units, three hard targets of 50% each and boundary weight 10. This is a conditional reconstruction. The [paper](https://www.nature.com/articles/s43247-026-03376-4) also compares the ecosystem values of different targets, a separate question.

| Change one assumption | Checkable consequence |
| --- | --- |
| Keep all inputs fixed | The [unique optimum](notes/03.zh-CN.md) selects 6,667 units. [Verification](notes/04.zh-CN.md) |
| Move three targets together from 49.995% to 50.005% | [52 intervals](tables/wetland-path.csv) involve just 22 units that ever switch. The largest symmetric difference is 13. |
| Keep 50% and allow each plan to cost up to 0.1% more | The largest possible symmetric difference is [between 574 and 591 units](notes/03c.zh-CN.md). The lower end is witnessed and the upper end is certified. |
| Allow independent, adverse relative errors in contributions | About [2.536 parts per million](notes/03d.zh-CN.md) can change the winner. This sensitivity calculation does not estimate real measurement error. |
| Replace hard constraints by proportional shortfall penalties | [Three rivals per target](notes/03f.zh-CN.md) define the relevant boundary at 50% and 60%. [Near-optimal feasibility](notes/03g.zh-CN.md) also depends on the cost margin. |

We have neither rerun the authors’ Marxan executable nor identified their actual selected map. The [cross-target analysis](notes/03b.zh-CN.md) leaves the published ranking open.

### New problems from the evidence

* **Classification.** For one [printed pair of statistics](notes/12d.zh-CN.md) and a single unweighted table of 3,338 observations, the minimum change in the reference counts is **53 units**, even allowing all predictions to change. That is a conditional distance between count vectors. It cannot tell us whether labels were ever changed. [Lean statement](checks/classification/lean/Minimum.lean) · [Averaging](notes/12e.zh-CN.md) · [Inverse problems](notes/15.zh-CN.md).
* **Scheduling.** Missing constraints ruled out a clean score comparison. The same inputs support a [minimax regret problem](notes/05.zh-CN.md) and a [failure threshold for a weekend timetable](notes/06.zh-CN.md).
* **Measurement design.** A [2017 table](https://arxiv.org/pdf/1704.05018v1#page=21) used 44 settings. Its 164 nonidentity BeH₂ terms need [41 for coverage](notes/08b.zh-CN.md). Two specified cost criteria each require at least 46 settings at their optima. A [shared menu](notes/08e.zh-CN.md) needs 47. State changes can reverse comparisons. [Rounding analysis](notes/08f.zh-CN.md).
* **Astronomy.** A [flat-coordinate model](notes/11b.zh-CN.md) reproduces all 406 memberships in one published table. That match cannot identify the historical code. Under the same 406-star budget a spherical alternative matches 99 objects in a second catalogue, versus 94 for the planar selection. [Three deletions](notes/11e.zh-CN.md) can reverse this under the main input convention. [Memberships](tables/sky-members.csv) · [47 groups at fixed radius](tables/sky-groups.csv).

## A separate result about knowledge diffusion

The search for applications exposed both the measurement table and the star catalogue. It also exposed a measurement problem of its own. In seven paired astronomy searches, restricting the search to titles moved the median recorded date **1,133 days later**. Software releases and technical reports can change a history in different ways. [Explore the evidence and definitions](../../diffusion/README.md).

## Reproduce this round

Run `python orchard.py verify round2` for the short check or `python orchard.py verify round2 --full` for the offline Python suite. The [guide](verification.md) separates exact reruns, summary checks, optional catalogue data, the PowerShell sweep and Lean replay. Open `rounds/02/notebook.zh-CN.html` after cloning to explore the interactive Chinese notebook offline. The [Chinese index](README.zh-CN.md#全部札记) preserves all 58 technical notes, including earlier bounds later strengthened.

Our next comparison should use separate readers, equal full-text budgets, an explicit sample of rejects and a separate category for unavailable inputs. A rule that finds useful data can earn credit for that even when it never produces a better score.
