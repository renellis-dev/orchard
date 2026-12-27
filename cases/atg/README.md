# Arithmetic tensor geometry

[简体中文](README.zh-CN.md) · [Orchard](../../README.md) · [Full proof](proof.md) · [Chinese PDF](paper.zh-CN.pdf) · [Lean project](lean/)

## [28 December · Arithmetic and spectral geometry](2026-12-28/README.md)

The follow-up gives an affirmative answer to [Tomar's three-page book question](2026-12-28/book.md), a proof of [Singh's overlapping tensor bound for every even order at least 18](2026-12-28/overlap.md), and [a partial answer to Eto's Question 4.13](2026-12-28/stars.md) for arbitrary nonzero rational supply. These research drafts rely on cited spectral geometry results and await independent review.

[Twenty notes](2026-12-28/README.md) · [Illustrated guide and proofs](2026-12-28/volume.pdf) · [Source register](2026-12-28/sources.tsv) · [Lean scope](2026-12-28/README.md#verify-the-claims)

The command `python orchard.py verify atg --full` now also runs the new finite checks. The two Lean builds are separate. The original study follows.

## 21 December · Four-party extraction

**Four people each receive a label.** The first two see the same row index, the last two the same column index. Each combination of a row and a column carries a coefficient. With one rational linear map per person, how many rows and columns can we keep while turning all the coefficients into ones?

We use [the readable-label inequality](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L736-L762) and [the square construction](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1870-L1908) from OpenAI's *Arithmetic tensor geometry* to study two questions in Tokuhiro Eto's [Hexagon 2612.04265v1](https://hexagonmath.org/2612.04265v1). This study is separate from the pilot. Research draft, 21 December 2026. No independent peer review yet.

## What can three copies do?

In [Eto's question on p. 58](https://hexagonmath.org/pdf/2612.04265v1#page=58), one input has coefficient $-1$ at $(0,0)$ and $+1$ elsewhere. Three copies give eight possible rows and columns each. Can we keep four rows and five columns without external assistance?

**No. The maximum product is 16, attained by four rows and four columns.** Complement the three-bit words, reorder them and apply the signs in the [witness](witness.json). Sum each outlined block on the left. For instance the bottom right block has five positive and four negative entries. Every sum is one.

![A signed eight-by-eight Walsh matrix with four groups of sizes one, one, three and three on each axis. Summing each outlined block yields a four-by-four matrix of ones.](blocks.svg)

The picture gives the lower bound. The upper bound has to cover **all** rational local matrices. By the known rank bound $M+N\le9$, a larger product requires either $4\times5$ or $3\times6$, up to exchange. We show that at equality the maps reduce to weighted groupings and rule out both shapes. See the [argument in §4](proof.md#4-three-copies-of-the-signed-tensor) and [formal statement](lean/Optimum.lean).

## What happens with many copies?

Replace $-1$ by any nonzero rational $\kappa$. [Eto's definition on p. 36](https://hexagonmath.org/pdf/2612.04265v1#page=36) measures the bits extracted per input, $\log_2(MN)/n$. Allow $J\le2^{\eta n}$ direct copies of the input power, take the supremum, then let $\eta$ decrease to zero. Can this rate reach two? See [the discussion on p. 61](https://hexagonmath.org/pdf/2612.04265v1#page=61).

**The rate is two.** Even with $J=1$, each side can keep $n-o(n)$ bits for every sufficiently large $n$. Repeating the optimum for three signed copies gives only $4/3$ bits per input.

The construction temporarily copies the row label to a third person, who can now cancel the row coefficients. We interpolate before reusing the shared label in another round. Reusing it too early gives a coefficient of $-45/2$ where zero is required. We kept the [failed shortcut](compose.py) as a regression test.

## Reproduce the checks

From the repository root, with Python 3.10+ and its standard library, offline.

~~~sh
python orchard.py verify atg
python orchard.py verify atg --full
~~~

- The basic run checks [evidence hashes](../../evidence.sha256), [finite exclusions and negative examples](verify.py), [small multi-round contractions](compose.py) and [intervals](region.py). See the [reference output](expected.txt) for the three component programs.
- `--full` also [starts from the path graph](crosscheck.py), checks 4,096 transformed coefficients and 256 outputs, regenerates the figure in memory and compares the witness with the four vectors in the Lean proof. It matches the source hashes and twelve named replay targets to the supplied records.
- Both commands run Python only. To check the proofs in Lean, start at the repository root with elan and Git installed. The first setup requires network access and additional disk space.

~~~sh
cd cases/atg/lean
lake update
lake exe cache get
lake build
lake env lean --run ReplayProject.lean
~~~

| Claim to inspect | Entry points |
| --- | --- |
| Four local maps, direct-copy budget and the limit | [Rate](lean/Rate.lean), [Limit](lean/Limit.lean) and `eto_extraction_rate` |
| All sufficiently large powers with no assistance | [Unassisted](lean/Unassisted.lean), [PureLimit](lean/PureLimit.lean) |
| Exact three-copy answer in the same coordinates | [Optimum](lean/Optimum.lean), [Bridge](lean/Bridge.lean) |
| Two further results | [Summand-dependent permutations](lean/Relabel.lean) and [edge-pair orbit obstruction](lean/Orbit.lean) |
| Recorded checks | [Build and axiom lists](checks/lean-check.txt), [kernel replay](checks/kernel-replay.txt) |

The formal results use Lean 4.19.0 and mathlib v4.19.0. Replay uses the same kernel. The sparse rectangular extension, simultaneous entropy region and two-error comparison are written proofs outside this formalization. See [§10](proof.md#10-verification-and-scope) for the exact scope.

The [Chinese typesetting source](proof.typ) builds with `typst compile proof.typ` in this directory. The 16-page PDF was built with the Typst 0.15.2 Python package (PDF creator metadata 0.15.1), Microsoft YaHei, Calibri and Libertinus Serif.

One AI assistant developed the proofs, code and checks. The translation from the source questions and any priority claim still need independent review. The model makes no claim about physical success probabilities. See [attribution and source terms](../../NOTICE.md).
