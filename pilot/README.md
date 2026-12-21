# What survived the first screen?

[简体中文](README.zh-CN.md) · [Orchard](../README.md) · [Method](../docs/method.md) · Evidence as of 19 December 2026

**Two routes were shorter on the printed tables.** A schedule that initially looked promising already had a published counterpart. For a third problem the original figure and table did not agree. Those three outcomes call for different next steps. This pilot tests how to tell them apart.

## How 100 papers became ten trials

| Stage | Evidence and limitations |
| --- | --- |
| Retrieve | [25 Crossref title queries](queries.json) × 40 ranked results, [942 different DOIs](search.csv) after merging repeated hits. 837 had index dates inside the window. |
| Select | [100 papers](index.csv) in 16 families, chosen for readable applied problems, usable inputs, diversity and testable alternatives. We found 32 by targeted search and chose 68 from Crossref. Six of the 32 also appeared in the search results, making **74** overlapping records. |
| Fix the comparison | [Cohort](cohort.json) and [ten primary metrics](primary.json) saved locally at 14:01:32 UTC. One scope correction ten seconds after the initial list and before the trials changed a non-primary entry. The primary list, order and metrics stayed the same. No external preregistration. |
| Check | Hold input, objective, units, hard constraints and feasibility standard fixed. Replay the strongest comparable baseline. Keep failures and inconclusive results. An improvement of at least 1% or one indivisible resource justified further review only after checking for earlier results. |

First formal publication in the observed record had to fall between 20 December 2025 and 19 December 2026 inclusive. A month-only date counted only if the entire month was in scope. An application with a discrete decision was eligible. We excluded reviews, corrections, purely continuous or generic methods and unconfirmed dates. We deliberately included a negative control.

The [screening notes in Chinese](screening.zh-CN.csv) distinguish a title and abstract screen from closer reading. Each row gives the input sought and why the paper advanced or waited. Labels describe the first selection. The [method guide](methods.zh-CN.csv) lists checkable evidence and common traps. This is a purposive sample. No population hit rate follows from it.

## Ten primary comparisons

Run `python orchard.py verify pilot` from the root. Each ID links to the study. The programs test selected claims against the bundled numerical inputs. They cannot check transcription just by rereading those same inputs. The source locators are there for that second step.

| Study and source location | What the check establishes | Inspect |
| --- | --- | --- |
| [P001 · Apple picking](https://doi.org/10.3390/agronomy16020272) · Eqs. 6, 15–16, Table 2, Fig. 8 | 30-point closed Euclidean tour **853.884515**. The best route read from the figure scores 865.549119 and the table reports 871.9. Conditional result, excluded from the two route gains. | [Data](data/apple.json) · [Proof tree](checks/apple.py) |
| [P002 · Football](https://doi.org/10.1007/s11590-026-02320-x) · Eqs. 1–9, §5.1 | 72 fixtures, 48 teams. Miles and zone changes go from (30,860.73, 4) to (29,851.08, 4) or (29,552.12, 6). Both alternatives already have public precedents. The check establishes feasibility and scores. | [Data](data/schedule.json) · [Replay](checks/schedule.py) |
| [P003 · Iberá amphibians](https://doi.org/10.30972/fac.3619063) · Appendix A, Table 3C, column S | All eight readings of the five-cell options miss *Rhinella bergi* in the 44-row table. Six disjoint supports force six cells. There are 16 minimum covers. The cause of the discrepancy is unknown. | [Data](data/ibera.json) · [Enumeration](checks/coverage.py) |
| [P004 · Garut deliveries](https://doi.org/10.33364/kalibrasi/v.24-1.2802) · Tables 3, 7–14 | Three trips, 12 stops, 100 packs per trip. **156.3 → 150.3 km** with fixed groups, **148.0 km** with regrouping. | [Data](data/garut.json) · [Exact routes](checks/routes.py) |
| [P005 · Timetable](https://ejurnal.undana.ac.id/index.php/fraktal/article/view/28759) · Tables 1–4, Fig. 2 | Eight colors are optimal. In clock time, rows 9 and 21 overlap for one teacher by 50 minutes and row 14 runs 30 minutes long. A two-row repair works under the stated 50-minute credit and back-to-back assumptions. | [Anonymized data](data/timetable.json) · [Replay](checks/timetable.py) |
| [P006 · Egg distribution](https://doi.org/10.59024/jisi.v4i4.2169) · Tables 1–7, especially 3 | One trip, eight stops, 1,200 kg against 1,300 kg capacity. **51.1 → 49.7 km**. | [Data](data/eggs.json) · [Exact routes](checks/routes.py) |
| [P007 · Pipe cutting](https://doi.org/10.1038/s41598-026-43977-9) · Eq. 2, Tables 3–5, 11 | 20, 15 and 8 mm sizes meet lower bounds of 1,025, 2,813 and 5,043 m. Attaining those totals needs per-stock leftover caps of at least 40, 12 and 8 cm respectively. Matching Table 11 details needs 40, 22 and 17 cm. | [Patterns](data/cutting.json) · [Dual bounds](checks/cutting.py) |
| [P008 · Assembly line](https://doi.org/10.3390/sci8110341) · Tables 1–6 | All nine minima for 17 tasks match the integer models. Tasks placed together need a common machine choice. This was the negative control. | [Data](data/stations.json) · [Exact check](checks/stations.py) |
| [P009 · Wind farm](https://doi.org/10.3390/electronics15143122) · Eqs. 1–20, Figs. 6–8 | Scenario 2 with 35 turbines gives 7,402.884 → 7,440.286 kW, a 0.503% cost-per-energy improvement, below threshold. Scenario 3 failed baseline replay. No claim of global optimality. | [Layouts](data/wind.json) · [Replay](checks/wind.py) |
| [P010 · Neutral atoms](https://doi.org/10.1038/s44335-026-00056-6) · Fig. 3A | The reconstructed 100-vertex graph has 236 edges, a 35-vertex independent set and a matching clique cover. There are 1,064 maximum sets. No link from this graph to each device run was established. | [Graph](data/kings.json) · [Count](checks/kings.py) |

### What the two route gains mean

The [route checker](checks/routes.py) uses distances in tenths of a kilometre exactly as printed, even where the triangle inequality fails. It checks the depot, every customer exactly once, capacity and trip count. Subset dynamic programming gives the shortest tour for each allowed group. Partitioning the customer set gives a global bound under the same trip count. These are established ideas, see [Held and Karp (1962)](https://doi.org/10.1137/0110015) and [Balinski and Quandt (1964)](https://doi.org/10.1287/opre.12.2.300).

For P004 the three new trips cost 21.8, 59.2 and 67.0 km with loads of 100, 80 and 95. The comparison replays the reported routes. It does not reproduce the original grouping heuristic end to end. Allowing reassignment gives 5.31% versus 3.84% for reordering alone. P006 improves by 2.74%. We found no equal or better public solution to either exact instance in our [targeted searches](prior-search.json). That leaves priority open. Real roads, contractual groupings or missing time windows could reverse the operational choice.

### Source details that matter

- P001 uses pairwise distance intervals derived from [the public coordinate workbook](https://github.com/JCDW123/Path-planning-for-a-Cartesian-apple-harvesting-robot-using-the-improved-grey-wolf-optimizer/tree/7b915df2a6da32827d857005ac6a982a1d87875e). Each floor is in units of 10⁻²⁰ in lexicographic pair order. The checker uses the intervals as inputs and verifies all 34 leaves of a branching proof.
- P002 uses the round and host restrictions of the [authors' model](https://github.com/hamidrezavalidi/FIFA_World_Cup_2026/tree/de630611aa8de6047ce4d52237527f907f07bdc4). [Kondo, Soh and Banbara's supplement](https://github.com/banbaralab/cpaior2027-drs-supplemental-materials/tree/e09304d75bc7df06717e6b982d431f21dba6cf83) rules out a claim of a new best distance for our two comparisons.
- [P021, cold storage](../cases/cold-chain/README.md), is an exploratory check within the cohort. [LiH](../cases/lih/README.md) and [wetlands](../cases/wetlands/README.md) are separate. None replaces an inconclusive primary result.

## Replay the keyword mistakes

```sh
python pilot/screen.py
python pilot/screen.py --title "K-nearest neighbor classification of iris flowers"
```

The second command proposes a tour for a classification task. In the historical queue, seven of the first ten suggestions were triggered by “nearest neighbor” in a classification or prediction context. The [rules](rules.json) saw the sample during development. Their first family agreed with **62 of 74** overlapping labels, with **65 of 74** in the top three. This diagnostic measures in-sample agreement with our labels.

[Features](features.csv) store four bits per family in order of increasing significance. Core match in title, core in abstract, secondary in title and secondary in abstract add 7, 4, 3 and 1 points respectively. The threshold is 3. Rule order breaks ties. The replay joins by search key, uses the recorded signal flags for queue order and checks the snapshot hashes. It cannot reconstruct the text from those bits. Supply your own title and optional `--abstract` to score a fresh example. The [next experiment](../docs/method.md) requires an unseen pool.
