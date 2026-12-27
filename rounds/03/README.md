# Round 3 · Ten papers, ten attempts

[Orchard](../../README.md) · [简体中文](README.zh-CN.md) · [Round 2](../02/README.md) · [Verification](verification.md) · [Sources](evidence/sources.json) · 28 December 2026

**Can one scheduling rule change the optimum more than 600-fold?** In the Korean baseball example, keep each team's home and away dates fixed and change the opponents. The smallest standard deviation of travel distance is 0.0992 km if a team can play two consecutive series against the same opponent at the same venue. Forbid consecutive series with the same host and visitor and the optimum rises to 62.3711 km. The [team totals](evidence/02-totals.csv) and [rounds](evidence/02-rounds.csv) let you check both schedules. The optimality claims require an additional solver run.

We tried familiar methods on ten different primary papers. A solution, a restricted result, a follow-up question and a failed improvement carry different kinds of evidence. Each paper counts once. The detailed arguments and [offline interactive notebook](notebook.zh-CN.html) are in Chinese. Choose **Download raw file** on the HTML page on GitHub and open the saved file in a browser to explore the examples without a connection.

```sh
python orchard.py verify round3
```

Run this at the repository root with Python 3.10+ and assertions enabled. The [verification guide](verification.md) separates what this checks from the longer searches and the arguments that need a reader.

## Where to start

**A finite lower bound.** Place four indistinguishable tokens on different vertices of the complete bipartite graph K₂,₉. A move takes one token along an edge to a vacant vertex. How many positions suffice to reach every position in at most one move? Two sources give an upper bound of 46. The [45-position construction](evidence/10.json) is easy to test against all 330 positions. The difficult direction is ruling out 44. The [argument](notes/10.zh-CN.md) reduces it to covering pairs, triples and quadruples. A fresh implementation of [the exclusion](checks/token45.py) would be particularly useful.

**A failed improvement.** We could not add a 75th point to the 7 × 7 × 7 grid without creating a collinear triple. The [local search](notes/08.zh-CN.md) establishes a narrower fact. Any different legal set of at least 74 points must discard at least 13 of the specified 74. A search confined to replacing 12 points cannot succeed. The global maximum remains open here.

## The ten attempts

Each number links to the detailed note. The second link identifies the primary source at the version used.

| Question and source | Method and result | What limits the claim? |
| --- | --- | --- |
| [01 · Tomography settings](notes/01.zh-CN.md) · [Ma et al.](https://arxiv.org/abs/2601.10059v1) | The printed array covers 523 of 540 triples. A unique minimum two-row replacement restores coverage. Hamming path extrema change from 95 and 192 to 100 and 190. | Fixed row sets with free endpoints. Check the transcription of Table II before drawing experimental conclusions. |
| [02 · Baseball travel](notes/02.zh-CN.md) · [Jeong et al.](https://arxiv.org/abs/1205.1299v1) | Itinerary dynamic programming and CP-SAT reduce the published schedule's recomputed 142.34 km spread to 62.37 km with no consecutive ordered rematches. Another schedule gives every team 5,796 minutes. | Table VI home dates and the 500-game calendar. Barring all consecutive rematches gives a feasible 94.04 km, with no optimality claim. |
| [03 · Magic figures](notes/03.zh-CN.md) · [Park](https://arxiv.org/abs/2609.05536v1) | Hitting sets and decision trees distinguish 154,656 oriented order-six figures with eight fixed clues or five adaptive clues in the worst case. Both bounds are tight on this set. | The 25,776 symmetry classes were already in [OEIS A391236](https://oeis.org/A391236). Identification is a follow-up question. |
| [04 · Burning the hypercube](notes/04.zh-CN.md) · [Bonato et al.](https://arxiv.org/abs/2505.10727v1) | A proposed pair of strategies bounds the first capacity K allowing at most n−2 rounds by C(n−16,2) &lt; K ≤ C(n,2)+9n for n ≥ 80. Thus K = n²/2 + O(n). | Earlier reveals remain eligible. The proof needs review, including the [smaller-dimensional bound](notes/04-linear.zh-CN.md). |
| [05 · Hexagon partitions](notes/05.zh-CN.md) · [Roldán](https://arxiv.org/abs/2612.12915v1) | Equidistribution gives a natural density of (3√3−5)/12, about 1.6346%, for attaining the defect bound. | Uses the [existing three-piece formula](https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Geometry/Polygons/Roldan/Main.html). The finite count through a million is a check on the calculation. |
| [06 · 120-cell parity proofs](notes/06.zh-CN.md) · [Waegell and Aravind](https://arxiv.org/abs/1309.7530v3) | A rank obstruction and a matching construction give a maximum of 147 bases. The witness uses 294 rays and includes 147 deletion assignments. | Each used ray occurs exactly twice. Criticality concerns the selected bases. |
| [07 · Sparse arrays](notes/07.zh-CN.md) · [Rajamäki and Koivunen](https://arxiv.org/abs/1803.02219v2) | Boundary induction gives at least eight nearest-neighbor pairs for full rectangular sum coverage. Equality requires both side lengths even and the four corners plus the odd checkerboard. | Both lengths ≥ 4. We minimize adjacency first, changing the priority in the source. |
| [08 · No three in line](notes/08.zh-CN.md) · [Nishida](https://arxiv.org/abs/2612.00585v1) | Exhausting exchanges of up to 12 points bounds the overlap of a different set of size at least 74 with the starting set by 61. | One reference set in fixed coordinates. No 75-point construction. |
| [09 · Star coloring](notes/09.zh-CN.md) · [Kırtışoğlu](https://arxiv.org/abs/2612.31272v1) | Unique continuation of 24 layer patterns gives six colors on C₃ □ C₄ □ Cₙ precisely for n divisible by six, seven otherwise. The smallest odd-side counterexample has 72 vertices. | The parity conjecture had already been disproved. The classification fixes the first two cycles and assumes n ≥ 3. |
| [10 · Four-token domination](notes/10.zh-CN.md) · [Benítez-Bobadilla et al.](https://arxiv.org/abs/2611.15124v1) | A cover and a finite exclusion give γ(F₄(K₂,₉)) = 45. [Suvagiya's bound](https://arxiv.org/abs/2612.00048v1) also gives 46 at this size. | One graph. The lower bound uses exhaustive computation. |

## How the sample was chosen

Six overlapping [arXiv title lists](evidence/sources.json) gave 4,415 distinct identifiers from 4,677 entries. Only three of our ten primary papers (05, 08 and 09) occur in those lists. We also searched older papers, later results, author pages and public numerical records. Four targets were identified at the start. The other six evolved during the search. Those identifiers describe the search pool. We read only a subset of the papers in full. The [selection notes](search.zh-CN.md), [69 search batches](evidence/queries.json) and [case ledger](evidence/attempts.csv) record prior work, exclusions and changes of objective.

The sample favors accessible inputs and discrete questions. It cannot estimate a discovery rate. The same AI assistant developed the arguments, wrote the checks and prepared the notes. None has independent peer review or an established priority claim. Please [report an earlier result, missing constraint or reproducible counterexample](../../CONTRIBUTING.md) with the source version and case number.

[Attribution and reuse](../../NOTICE.md) · [Checksums](../../evidence.sha256)
