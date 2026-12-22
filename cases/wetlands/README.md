# One optimal score, many wetland maps

[简体中文](README.zh-CN.md) · [Orchard](../../README.md) · Yellow River Delta follow-up, 19 December 2026

**22 December follow-up** · [The 50% target, near-optimal maps, uncertainty and penalties](../../rounds/02/README.md#yellow-river-delta) · [Reproduce](../../rounds/02/verification.md)

Two equally good solutions can disagree on **237 planning units** at the 10% target. The smallest and largest optima have identical management cost and boundary length. Yet they differ by **2.27 percentage points** of total coverage for the second ecosystem service.

This is a conditional result on archived tables. It depends on which units are locked, which units of measurement are used, and how the score is defined. Here is the entire mechanism in one row of data.

## Try adding unit 14947

In [pu.dat](data/pu.dat) this unit is optional and free. It never appears in [bound.dat](data/bound.dat). In [puvspr.dat](data/puvspr.dat) it contributes 7.39199996, 29.99984914 and 4.167800039 to the three services. Adding it can increase all three totals without changing either cost term. **215** optional units have zero recorded price and no listed boundary. All 215 benefit the first two services and 44 benefit the third. Why the entries look that way in the field is an open question.

## How the ecological problem becomes a graph cut

In these tables, **3,813 of 16,941** units have status 2. Lock them in. For each service, divide the sum over locked units by the total on all units. The results are **28.063903%, 29.488300% and 25.784405%**. Every additional contribution is nonnegative. Any permitted set has already cleared both the 10% and 20% thresholds.

Assume the same locks at each target, no additional constraints and no shortfall penalty once a target is met. This leaves management cost plus a boundary length modifier (BLM) times the exposed boundary, all in the units printed in the tables. At **fixed BLM**, switching between the two low targets cannot change the optimal sets.

A familiar [binary image segmentation technique](https://www.robots.ox.ac.uk/~cvrg/trinity2005/kolmogorov_zabih_pami04.pdf) now applies.

1. Put selected units on the source side. Give each unit a sink edge for its price plus any weighted self-boundary.
2. Charge a shared boundary once, only when its endpoints fall on opposite sides. Use its weighted length as an undirected capacity.
3. Link the source to each locked unit with capacity greater than the cost of selecting everything. Compute a maximum flow. Matching feasible flow and cut values certify an optimum.

The verifier uses integers scaled by 10⁹, with another factor of ten at BLM 0.1. Source-reachable units in the residual graph must be in every minimum cut's source set. Units that can reach the sink must be out. The remaining connected components are small enough to enumerate. For each choice the [checker](verify.py) tests both closure under residual arcs and the change in the original cost and boundary terms.

| Target / role | BLM | Smallest – largest set | Exact minimum | Service 2 coverage | Evidence |
| --- | ---: | ---: | ---: | ---: | --- |
| 10% | 0.1 | 3,890 – 4,127 | 459,004.287100261 | 29.7139% – 31.9881% | [Sets](certificates/membership10.csv) · [Flow](certificates/flow10.json) |
| 20% | 100 | 3,906 – 4,141 | 130,175,742.600033097 | 29.7861% – 32.0400% | [Sets](certificates/membership20.csv) · [Flow](certificates/flow20.json) |
| Both, fixed weight | 1 | 3,898 – 4,133 | 1,628,360.500153447 | 29.7521% – 32.0060% | [Sets](certificates/membership.csv) · [Flow](certificates/flow.json) |

Scores with different BLMs are **incomparable**. These scores have no direct monetary interpretation. Membership tables list only units present in the largest optimal set. At BLM 0.1, 218 free binary choices and three components with 6, 9 and 32 choices give **27 × 2²²⁴** distinct optima. At the other two weights the count is **3 × 2²²⁶** each.

## Where the inputs come from

- [Zhi et al., 2026, Eq. 1 and Figs. 3–4](https://www.nature.com/articles/s43247-026-03376-4) evaluate targets from 10% through 90%. [Supplementary Fig. 2, p. 9](https://static-content.springer.com/esm/art%3A10.1038%2Fs43247-026-03376-4/MediaObjects/43247_2026_3376_MOESM2_ESM.pdf#page=9) labels the 10%, 20% and 50% runs with BLMs 0.1, 100 and 10.
- The [archived configuration excerpt](data/archive.json) has BLM 1, ten repetitions and one million iterations. The paper describes 100 repetitions per level. A single example configuration cannot tell us which runs produced the published figures. No per-level logs or selected sets accompanied these inputs.
- In the [Marxan manual](https://marxansolutions.org/wp-content/uploads/2022/08/Marxan-User-Manual_FINAL_Sep2021-1-1.pdf), §§5.3.1.2, 5.3.1.5, 5.3.2.2 and 5.3.3.3, the initial fraction in `input.dat` and the target proportions in [spec.dat](data/spec.dat) play different roles. The archive shows 0.5 for the former and three entries of 0.6 for the latter. Each line of the latter file is quoted. We used the printed values and did not test the original parser.

We deliberately set the three targets together to 10% or 20% for this reconstruction. For the weights tested here, even the largest optimum covers less than 30% of service 3. The shortcut therefore cannot justify extending these results to the paper's **50% recommendation**. Testing that would require the actual per-level settings, output maps, penalty definitions and downstream valuation. We have not run the authors' software or independently validated the ecological assumptions.

## Verify and rebuild

```sh
python orchard.py verify wetlands --full
```

This checks each saved flow, rejects six damaged versions per case, verifies the membership tables, then regenerates the flows in memory. The [solver](solve.py) and [verifier](verify.py) are separate implementations written by the same AI assistant. External replication is welcome. To compare the bundled records with a separately downloaded archive, run `python cases/wetlands/verify.py --source-zip YRD_dataset.zip`.

Liehui Zhi, Xue Li, Xiaowen Li, Tiantian Ma, Weihua Guo, Baoshan Cui and Dawei Wang, [An integrated strategy maximises cobenefits of conservation and restoration for ecosystem services in coastal wetlands](https://doi.org/10.5281/zenodo.18634553), 13 February 2026. The four files under [data](data/) are unchanged members of `MarxanData/input/`, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The seven configuration fields are an excerpt. Orchard supplied the reconstruction, code and certificates.
