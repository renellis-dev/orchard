# Arithmetic tensor geometry and spectral geometry

[简体中文](README.zh-CN.md) · [Arithmetic tensor geometry](../README.md) · [Proof volume](volume.pdf) · [Sources](sources.tsv) · [Scope and prior work, in Chinese](review.zh-CN.md)

**Research drafts, 28 December 2026.** One AI assistant developed the arguments, the formal statements and the checks. The results depend on the papers cited in each note, including recent preprints. They have not been independently reviewed. This collection is separate from Orchard's pilot and cross-disciplinary samples.

## Three starting points

**What does a shared label cost on a three-page book?** Three points lie at height one above the same foot on different pages. The fourth is on the spine at distance $L$. [Note S](book.md) gives an affirmative answer to [Tomar, Question 10.1, v9](https://hexagonmath.org/pdf/2612.00226v9#page=79). The argument uses a deletion difference from [Yan and Gan, Lemma 8.2](https://hexagonmath.org/pdf/2612.05934v1#page=29). It proves

$$
\delta\ \ge\ \frac{4}{3}+\frac32\sqrt{1+L^2}-\frac12\sqrt{L^2+1/9}
\ >\ \frac34(1+\sqrt3+L)+\frac{2}{25}.
$$

The question asks for $L>1/\sqrt3$. The displayed estimate holds for $L\ge0$. The exact price remains undetermined. See [the two-end argument](lean/Book.lean) and [the Chinese proof](spectral.zh-CN.md).

**Can all the overlapping factors be maximally expensive at once?** Place a tensor on every subset of $2m-1$ out of $2m$ parties, with each active dimension at most an integer $D\ge2$. [Note T](overlap.md) proves [Singh's Conjecture 1](https://hexagonmath.org/pdf/2612.07882v1#page=1) for $m\ge9$ over any field. The sharp universal upper bound on the product's asymptotic rank is $D^{2m(m-1)}$. The matching example giving equality is Singh's Proposition 2. The proof uses one ordered list for every deletion. The general cases of four through sixteen parties remain outside the proof.

**When do two types of approximation buy nothing?** [Note G](stars.md) handles [Eto's Question 4.13](https://arxiv.org/pdf/2612.39031v1#page=25) for any nonzero rational supply and any target with one local rank equal to the product of the other local ranks. Exact and modular asymptotic restriction have the same extra-copy exponents in this family. See [the elementary Chinese proof](proof.zh-CN.md) and [the rational star theorem](lean/Round.lean). The unrestricted question is open.

## All twenty notes

The [volume](volume.pdf) has a Chinese guide on pages 1–59 and English proofs on pages 60–217. Click a letter on the cover to jump to a proof. Its upper left header links back to the guide. [LaTeX sources](tex/) are provided for the English notes. The proof volume is the typeset reference when a browser does not render an equation.

| Notes | Topic | PDF pages |
| --- | --- | ---: |
| [A](transfer.md) · [B](square.md) · [C](sparse.md) | Non-crossing cuts, the square test and sparse coefficient matrices | 60–85 |
| [D](grid.md) · [E](mixed.md) · [F](collision.md) | Crossing cuts, mixed labels and the four-site collision estimate | 86–112 |
| [G](stars.md) · [H](flags.md) · [I](height.md) · [J](onesided.md) | Star targets, flags, coefficient height and one-sided bounds | 113–143 |
| [K](frames.md) · [L](path.md) · [M](broadcast.md) | Common frames, the sharp cost of cut tests and public labels | 144–167 |
| [N](weighted.md) · [O](signed.md) · [P](positive.md) | A lower bound above 2.9058501464 bits for the four-party example, signed maps and nonnegative maps | 168–194 |
| [Q](rates.md) · [R](rectangular.md) | Square and rectangular matrix multiplication from the three-party W tensor | 195–207 |
| [S](book.md) · [T](overlap.md) | The three-page book and overlapping tensors in even order | 208–217 |

## Verify the claims

From the repository root run the following with Python 3.10 or later and assertions enabled. The programs use the standard library and run offline.

~~~sh
python orchard.py verify atg
python orchard.py verify atg --full
~~~

The first command includes [the earlier study](../README.md), file integrity and a check that all 245 named Lean declarations have matching log entries. The second also runs the nineteen [finite checks](check/). From this directory, `python -B verify.py` runs the new collection alone. The [recorded outputs](logs/) are comparisons, not fresh Lean builds. To build the formal proofs again, use Linux with Lean 4.19.0 and a built mathlib v4.19.0. Starting in this directory, run

~~~sh
PROOF_DIR="$PWD/lean"
cd /path/to/mathlib4
lake env bash "$PROOF_DIR/run.sh"
~~~

The script compiles into a fresh temporary directory and prints the axioms for each theorem and lemma. The [check list](lean/Check.lean) and [build script](lean/run.sh) name the modules in dependency order.

- [Book](lean/Book.lean) assumes the stated end-price properties and checks the midpoint, right derivative and margin.
- [FaceScale](lean/FaceScale.lean) gives `Orchard.Faces.overlapping`. Read its `Diameter` inputs before interpreting the theorem. It covers the normalized positive-slack geometry. The tangent and spectral inputs, the zero-slack case and transfer to tensor rank are in the paper.
- [Round](lean/Round.lean) proves the equivalence for standard rational stars. The constant-factor refinement and passage to general representatives are paper arguments.
- For the scope of the other modules and numerical checks, see the [verification notes](README.zh-CN.md) and the individual manuscripts.

The [source register](sources.tsv) records 53 source PDFs by link, version evidence, retrieval time, page count and SHA-256. Those files and external libraries are not redistributed. See [attribution and reuse](../../../NOTICE.md). When reporting a discrepancy, include the note, page, exact claim or Lean declaration and the commit tested.
