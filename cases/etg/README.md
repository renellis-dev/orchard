# Euclidean tensor geometry

[简体中文](README.zh-CN.md) · [Orchard](../../README.md) · [Full proof](proof.md) · [Chinese PDF](paper.zh-CN.pdf) · [Lean project](lean/) · [Source notes in Chinese](sources.zh-CN.md)

**There are ten black vertices but fifteen sites.** Each edge of the drawing is a site. For every two edges that meet, charge the distance between their sites. How large can the thirty charges be in total?

For this cubic bridge, [Tomar](https://hexagonmath.org/pdf/2612.00226v8#page=50) gave the grouping value $64/3$. [Lepiarz](https://hexagonmath.org/pdf/2612.02049v1#page=4) gave a local estimate implying an upper bound $107/5$. We close the **$1/15$ gap**. The normalized Ptolemaic maximum is **$64/3$**. Exactly **100 labelled distance matrices** attain it.

![Two halves sharing edge 7. Circles, diamonds and squares map to A, B and C on the right.](bridge.svg)

## Read the left half first

The seven internal edges and the bridge are labelled `AABBACCC`. On the right-hand triangle this gives one zero distance, eight charges of $2/3$ and six of $8/9$. The sum is $32/3$. The scale is fixed by the [quadratic mass inequality](proof.md#1-problem-and-result).

Could eight distinct locations do better? [Three certificates](certificates/) cover the 28 real distance coordinates. Equality forces one of ten templates. Each side can choose independently. The [mass constraint fixes every cross distance](proof.md#5-why-there-are-no-free-cross-distances), giving $10\times10$ labelled matrices in six symmetry orbits.

- [Generalization](lean/Bouquet.lean). For $m$ copies meeting at the port, the value is $32m/3$ and the count is $10^m$.
- [Stability](lean/Stability.lean). A deficit $\Delta$ permits at most $256\sqrt{\Delta}$ error in any entry from a single optimizer. [Perturbations](lean/Perturbation.lean) show the exponent cannot be increased.
- [Tensor corollary](proof.md#7-tensor-consequence-and-the-role-of-euclidean-geometry). The graph tensor of the bridge's line graph has asymptotic rank $n^{64/3}$ under Tomar's (H1), (H3), (H5), (H6), (H13). The dimension of each wire is $n$. Over infinite fields (H3) drops out. OpenAI's geodesic extension and curvature argument yield the upper-bound setting. The lower bound uses rectangular matrix multiplication.

## Verification

From the Orchard root, with Python 3.10+ and only the standard library, run

~~~sh
python orchard.py verify etg
python orchard.py verify etg --full
~~~

The basic check [expands 619 terms](verify.py), runs 15 negative controls, [regenerates the Lean data](render_lean.py) and [matches source hashes to transcripts](audit.py). The full check also [interpolates the residuals independently](crosscheck.py), [recounts the small cubic graphs](small_orders.py) and [rebuilds the figure](diagram.py). See [expected output](expected.txt).

For an actual Lean build and kernel replay, use elan and Git. The first setup needs network access and disk space for mathlib.

~~~sh
cd cases/etg/lean
lake update
lake exe cache get
lake build
lake env lean --run ReplayProject.lean
~~~

Start with [the 19 audited names](lean/OrchardETG.lean), [the hypotheses](lean/Ambient.lean) and [the main statements](lean/Bouquet.lean). See the [build transcript](checks/lean-check.txt) and [kernel replay](checks/kernel-replay.txt). The optional [search reconstruction](discover.py) uses Python 3.12.14, NumPy 2.3.5, SciPy 1.16.3, Clarabel 0.11.1 and SymPy 1.14.0. Run `python cases/etg/discover.py` to compare all recovered weights in memory. Other numerical libraries may change the search path.

The [typesetting source](proof.typ) reads the weight tables as decimal text. The [17-page PDF](paper.zh-CN.pdf) prints all 619 entries on pages 12–17. With PyMuPDF (tested on 1.26.7), `python cases/etg/check_appendix.py` compares each printed entry with its source and runs both validators on the extracted weights in a temporary directory. The paper links to [the exact proof and data commit](https://github.com/renellis-dev/orchard/tree/1c517d479d9ff7c24351ef95d952fb9bf1a1930e/cases/etg).

Research preprint, 21 December 2026. Lean 4.19.0 and mathlib v4.19.0 cover the real metric statements. Graph translation, symmetry orbit counting, external tensor results and priority need separate review. The same AI assistant produced the manuscript, software and formalization. See [attribution and reuse](../../NOTICE.md).
