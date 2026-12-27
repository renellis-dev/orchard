# A two-error bound for partition rank with crossing cuts

**Orchard · Research note D · 28 December 2026 (UTC+8)**<br>
A proposed additional necessary condition for the comparison in Eto's Question 4.13. The argument here does not use the Schur or laminar machinery of note A. The finite result concerns the **total** partition rank over all cuts, without prescribing a separate budget on each cut.

## 1. A finite estimate

For a $k$-tensor $T$ of format $a_1,\ldots,a_k$, $k\ge2$, let $\operatorname{PR}(T)$ be the minimum number of terms each factoring across some nontrivial bipartition. The cut can vary between terms. Regard $T$ as a multilinear form. Set $d=k-1$ and $D=\prod_{i=1}^d a_i$. Write $Z_T$ for the common zero locus of the coordinates of $T(x_1,\ldots,x_d,\cdot)$ over an algebraic closure. The geometric rank $\operatorname{GR}(T)$ is the codimension of $Z_T$.

**Theorem 1.** Suppose $X$ is integral, $P$ has rational entries with a common positive denominator $a$ (so $R=aP$ is integral), and

$$
             X=P+MZ+L,\qquad Z\ \text{integral},\quad
                     M\in\mathbb Z_{>0},\quad\|L\|_\infty\le M^{-1}.                \tag{1}
$$

Let $B>d$ be an integer such that

$$
                      D(B-1)^d\max(1,\|X\|_\infty)<M.                             \tag{2}
$$

For $C=\max(2,D(B-1)^d\|R\|_\infty)$ one has

$$
       \operatorname{GR}_{\mathbb Q}(X)\le
          \frac{d\log(2C)}{\log(B/d)}\,\operatorname{GR}_{\mathbb Q}(P).           \tag{3}
$$

Any logarithm base can be used in the ratio. Consequently

$$
       \operatorname{PR}_{\mathbb Q}(X)
          \le 6(2^{k-1}-1)^2\,\frac{d\log(2C)}{\log(B/d)}
                    \operatorname{PR}_{\mathbb Q}(P).                            \tag{4}
$$

The constants do not depend on heights of any partition-rank decomposition. Even the restriction maps producing $P$ do not occur in (3).

## 2. Proof

We use the following external inputs.

- Baily–Lampert [BL, Thm. 2.5(2)] prove that over a finite field the analytic rank is at most $d$ times geometric rank for a $(d+1)$-linear form. Equivalently, over $\mathbb F_p$, the probability of $T(x_1,\ldots,x_d,\cdot)=0$ at independent uniform vectors is at least $p^{-d\operatorname{GR}(T)}$. Unequal dimensions cause no problem, since one may pad each input with unused coordinates to a common dimension.
- Chen–Ye [CY, Thm. 4.11] prove $\operatorname{GR}\le\operatorname{PR}\le 6(2^{k-1}-1)^2\operatorname{GR}$ over a perfect infinite field, including $\mathbb Q$.
- We recall the projective dimension and degree facts used below, to specify precisely the estimates and the directions of specialization. The underlying tools are the Hilbert dimension theorem, the principal ideal theorem and the degree inequality for a hypersurface section.

**Step 1. Reduction and a change of distribution.** Choose a prime $C<p<2C$ by Bertrand's postulate. Reduction of $R$ satisfies

$$
                 \operatorname{GR}_{\mathbb F_p}(R\bmod p)
                   \le\operatorname{GR}_{\mathbb Q}(R)
                    =\operatorname{GR}_{\mathbb Q}(P).                           \tag{5}
$$

Indeed the equations of $Z_R$ are homogeneous of degree $d$ over the integers. In each degree the multiples of the equations by monomials span the corresponding ideal piece over either field. The dimension of that span cannot go up after reduction, by matrix minors. The quotient Hilbert function cannot go down, so the affine dimension cannot go down either. This argument does not assume that a minimal decomposition of $P$ reduces modulo $p$.

Take $u_i,v_i$ independently uniformly on $\{0,\ldots,B-1\}^{a_i}$ and $x_i=u_i-v_i$. Modulo $p$ the probability of $R(x_1,\ldots,x_d,\cdot)=0$ is at least the uniform finite-field probability. Replace the uniform blocks by these differences one at a time. With all other inputs fixed, the condition on the block being replaced is membership in the kernel of a linear map $A$. For independent identically distributed $u,v$ the probability is

$$
             \Pr(Au=Av)=\sum_y\Pr(Au=y)^2\ge |\operatorname{im} A|^{-1},
$$

the probability for a uniform vector. The inequality is Cauchy–Schwarz. Average over the other blocks at each step. By (5) and [BL] our grid of differences therefore has zero probability at least

$$
                            p^{-d\operatorname{GR}_{\mathbb Q}(P)} .               \tag{6}
$$

**Step 2. The two errors.** Each integer coordinate of the contraction of $R$ on the grid has absolute value at most $C<p$. Thus zero modulo $p$ is zero over the integers and $P$ also contracts to zero. On those inputs the contractions of $X$ and $MZ$ differ by an integer of absolute value at most $D(B-1)^d/M<1$. They agree. But the contraction of $X$ has absolute value strictly less than $M$ by (2), so it vanishes. This uses both the divisibility and the real bound in (1) without applying any potentially large inverse.

**Step 3. A grid upper bound.** In the $N=2\sum_{i=1}^d a_i$ variables $(u_i,v_i)$, the condition $X(u_1-v_1,\ldots,u_d-v_d,\cdot)=0$ has codimension $r=\operatorname{GR}_{\mathbb Q}(X)$. The linear difference map is surjective with a complementary set of free coordinates. Its equations have degree $d$. The probability on the product grid is at most

$$
                                      (d/B)^r.                                   \tag{7}
$$

Here are details of this bound. Over the algebraic closure choose successively $r$ linear combinations of the equations. After $j<r$ proper cuts, every irreducible component of the current variety has dimension $N-j$, strictly larger than the dimension of the common zero locus. Hence one can avoid vanishing identically on any component by avoiding finitely many proper linear subspaces of coefficients. A proper hypersurface section decreases dimension by one and multiplies the sum of component degrees by at most $d$. This follows by projective closure and the hypersurface degree inequality, discarding components at infinity. Thus the required locus is contained in a pure $(N-r)$-dimensional variety of degree at most $d^r$. An irreducible affine variety of dimension $m$ and degree $e$ has at most $e B^m$ grid points. For $m=0$ this is the degree bound. For $m>0$ select a nonconstant coordinate and slice at its $B$ allowed values. Each nonempty section has dimension $m-1$ and total degree at most $e$, so induction and addition over components prove the claim. Dividing by $B^N$ gives (7).

Combine (6) and (7), then use $p<2C$ to obtain (3). Applying [CY] gives (4). $\square$

## 3. Consequence for Eto's two-error order

Let $X,Y$ be nonzero integral representatives. Use the order and copy-exponent conventions of note A. In a conversion at exponent $\gamma$ with slack $\varepsilon$, put $X_n=X^{\otimes n}$ and let $P_n$ be the sum of $J_n$ images of $Y^{\otimes n}$ in that definition.

**Corollary 2 (constant loss per conversion sequence).** For each fixed slack choose a sufficiently large precision rate $c$, independent of the height constant of the maps. For all sufficiently large $n$ in that sequence,

$$
                 \operatorname{PR}_{\mathbb Q}(X_n)
                         \le C_* J_n \operatorname{PR}_{\mathbb Q}(Y^{\otimes n}), \tag{8}
$$

where $C_*$ does not depend on $n$.

*Proof.* Take $B=2^n$ in (2), $M=2^{cn}$, and choose $2^c>D\,2^d\max(1,\|X\|_\infty)$ with $D$ now for one copy of $X$. This suffices at all powers since the product of the first $d$ dimensions becomes $D^n$. For this fixed precision the maps have dyadic height at most $Hn$ for a fixed integer $H$. A common denominator of $P_n$ is $2^{kHn}$, and the entries of the cleared $R_n$ satisfy

$$
 \|R_n\|_\infty\le J_n\,2^{2kHn}
                 \left(\prod_{i=1}^k\dim Y_i\right)^n \max(1,\|Y\|_\infty)^n .
$$

Consequently $\log(2C)=O(n)$ while $\log(B/d)$ grows linearly. Now apply (4). Ordinary partition rank is subadditive for a sum and nonincreasing under a product of local linear maps. This gives (8). $\square$

It follows that

$$
 \limsup_n\operatorname{PR}(X^{\otimes n})^{1/n}\le
 2^{e_{\rm M}(X,Y)}
 \limsup_n\operatorname{PR}(Y^{\otimes n})^{1/n}.                                 \tag{9}
$$

The same conclusion holds for lower limits. The statement is meaningful independently of convergence. Using the convergence theorem announced in [B, Thm. 1], one may replace both by limits. By [CY], replacing partition rank on either side by geometric rank has no effect on the exponential rates. These tests also apply after tensoring both sides with any fixed nonzero rational tensor on the same sites. For that assertion clear its denominators and increase the inner precision to cover its exponential entry growth.

This estimate handles crossing cuts all at once, but it cannot distinguish how the available total rank is allocated between them. It does not assert that the growth rate in (9) is a multiplicative spectral point, or that crossing Schur projections commute.

## 4. A finite check of the probability bounds

Consider the trilinear contraction

$$
        (x,y)\longmapsto(x_0y_0-x_1y_1,\ x_0y_1).
$$

Its zero set is the union of the three codimension-two linear spaces $x=0$, $y=0$ and $x_0=y_1=0$. For $B=3$ a difference coordinate lies in $[-2,2]$. The two displayed contractions have absolute values at most $8$ and $4$ over the integers. This permits $p=11$ for checking the zero-lifting step, using the actual number of nonzero summands in place of the coarser bound $D=4$.

Start with two uniform two-dimensional vectors over $\mathbb F_{11}$, then change the left input and then the right input to differences of independent uniform vectors from $\{0,1,2\}^2$. The three zero probabilities in order are

$$
                \frac{31}{1331}\ \le\ \frac{149}{1089}\
                         \le\ \frac7{27}\ \le\ (2/3)^2 .
$$

For example, once both inputs have changed, the three components each have probability $1/9$. The first and third, and the second and third, each intersect with probability $1/27$. The intersection of the first two is the triple intersection. Inclusion-exclusion gives $7/27$. The same count holds before reduction, consistent with the height bound. The script finite.py checks the full distributions with rational arithmetic. This test concerns the probability comparison and lifting on a small grid. The general crossing-cut application of §3 uses the rank theorems cited in §2.

## References

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), Question 4.13 and Proposition 4.12.
- [A] OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L914-L961), §5.1.
- [BL] Benjamin Baily and Amichai Lampert, [Strength is bounded linearly by Birch rank](https://arxiv.org/pdf/2410.00248#page=4), Definition 2.4 and Theorem 2.5(2).
- [CY] Qiyuan Chen and Ke Ye, [Geometry of multilinear varieties over infinite fields and its applications](https://arxiv.org/pdf/2605.04859), Theorem 4.11. See also [Partition rank is linearly equivalent to analytic rank over finite fields](https://arxiv.org/pdf/2611.30721), §7.4.
- [B] Sayed Barez, [All cuts at once](https://hexagonmath.org/pdf/2612.06905), Theorem 1, used only for the optional assertion that the limits exist.
