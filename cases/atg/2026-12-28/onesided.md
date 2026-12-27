# Noncrossing cuts with only one size bound

**Orchard · Research note J · 28 December 2026 (UTC+8)**<br>
A refinement of the finite transfer argument in note A. It addresses the height-free congruence order of Eto's Definition 8.3, as well as arbitrary rational approximations with just a small real error. All logarithms are binary.

## 1. Which bound can be dropped?

Fix a nonzero integral target $X$ of order $k\ge2$ and format $a_1,\ldots,a_k$. Put $D=\prod_i a_i$ and $M=\max(1,\|X\|_\infty)$. Let $P$ be a rational tensor in the format of $X^{\otimes n}$, $n\ge1$. The available identity at precision $c$ is

$$
                X^{\otimes n}=P+2^{cn}Z+L,\qquad
            Z\ {\rm integral},\quad\|L\|_\infty\le2^{-cn}.          \tag{1}
$$

Use the least positive integer $d(P)$ for which $d(P)P$ is integral. Define

$$
  h_*(P)=\min\big\{\log\max(1,\|P\|_\infty),\ \log d(P)\big\}.
$$

This bound concerns the **result after summation**. It puts no individual bound on the local matrices and one may use a different side of the minimum at every power. On the denominator side a common denominator is essential in this statement. The dyadic assumption is unnecessary.

Let $\mathcal B$ consist of $l\ge1$ nonempty proper subsets of the sites, with any two disjoint or nested. Write $V_S=\bigotimes_{i\in S}(\mathbb Q^{a_i})^{\otimes n}$. A tensor is covered with budgets $(r_S)$ if

$$
              P\in\sum_{S\in\mathcal B} U_S\otimes V_{S^c},
                 \qquad U_S\subset V_S,\quad \dim U_S\le r_S.       \tag{2}
$$

Equivalently it is a sum of tensors, one per cut, each of rank at most its budget on that cut.

**Theorem 1 (one-sided bound).** There are constants $c_0,C$ depending only on $X$ and the family such that whenever (1) holds at $c\ge c_0$ and $P$ admits (2), the tensor $X^{\otimes n}$ itself is covered over $\mathbb Q$ with budgets

$$
                          (C+h_*(P)/n)\,r_S .                       \tag{3}
$$

This is a constant loss at ordinary exponential magnitude **or** ordinary exponential common denominator. It has subexponential loss even if the smaller bit bound is $2^{o(n)}$.

Two cases are worth isolating. With no real error, $P$ is integral and $h_*(P)=0$, even if its entries are arbitrarily large. With no high error, $\|P\|_\infty\le M^n+1$, even if its denominator is arbitrarily large. The theorem therefore applies to either error alone with no height bound at all. It does not apply without loss to arbitrary simultaneous errors and unbounded sizes on both sides, as one sees from note I.

## 2. Splitting the covering without increasing its size

We first prove a fact about (2). On the real side the $U_S$ may be replaced by subspaces of no larger dimensions so that there is a decomposition

$$
                    P=\sum_S P_S,\qquad
          P_S\in\widetilde U_S\otimes V_{S^c},\quad
          \|P_S\|_2\le\|P\|_2 .                                     \tag{4}
$$

The norms here are Euclidean on all coefficients. On the integral side there is a possibly different choice of subspaces giving a decomposition with $d(P)P_S$ integral. Moreover in a suitable integer basis of each $\widetilde U_S$ the coefficients of $d(P)P_S$ along that basis are integer vectors. These are alternative constructions.

To prove both statements, process the nodes from children to parents. At node $S$ take $B_S^0$ to be the tensor product of the residual subspaces of its maximal proper children, with full factors on the other sites in $S$. Let $\pi_S^0$ be the corresponding product of residual projections on $V_S$, identity on unused factors. Choose

$$
       \widetilde U_S=\pi_S^0 U_S,\qquad
       B_S^0=\widetilde U_S\oplus B_S^1.
$$

Project within $B_S^0$ onto $B_S^1$ along $\widetilde U_S$ and precompose with $\pi_S^0$, obtaining $\pi_S$. In the real construction choose orthogonal projections. In the integral construction choose a split of the integer lattice inside $B_S^0$: its intersection with the rational subspace $\widetilde U_S$ is saturated, so a basis extends to a basis of the lattice. This follows, for example, by Smith normal form. Take the complement given by the other basis vectors. Inductively all residual projections are integral in this construction. Indeed the product $\pi_S^0$ is integral and fixes every integer vector in its image.

Apply the residual projections to the current tensor in traversal order, recording the discarded part $P_S$ at each node. Just before $S$ the current tensor belongs on that shore to $B_S^0$. The discarded part has the required support, with the chosen norm or lattice control. In the integral case, contracting $d(P)P_S$ against a complementary coordinate yields a lattice vector in $\widetilde U_S$, proving the basis claim. The final residual map is the product of the maximal projections because each parent absorbs its child projections. It annihilates (2): the node $S$ kills the remaining image of $U_S$ and no ancestor can restore it. Thus there is no residual. This proves (4) and its lattice version.

## 3. Short test rows

Choose the following convenient constants:

$$
 \begin{aligned}
    a&=1+\lceil\log D\rceil,\qquad m=\lceil\log M\rceil,\\
    c_0&=(l+1)a+m+2,\qquad b=(l+3)a+\lceil\log(4l)\rceil,\\
    C&=(l+1)a+b+c_0+3 .
 \end{aligned}
$$

Use the integral splitting when $h_*=\log d(P)$ and the orthogonal one otherwise. Build row spaces over $\mathbb Q$ in the same order as before, beginning with coordinate rows. At $S$, take $B_S$ to be the tensor product of the chosen child row spaces and all unused coordinate row spaces on $S$, with its product basis. Suppose the basis has $u$ elements. Consider their linear combinations with coefficients in $\{0,\ldots,2^n-1\}$. There are $2^{nu}$ distinct rows.

Color each row by one datum per vector in the chosen basis of $\widetilde U_S$. For the integral case use the integer basis above and record each pairing modulo $d(P)2^{c_0 n}$. For the other case choose a real orthonormal basis and record the floor of each pairing divided by

$$
                              \delta=2^{-h_*(P)-bn}.
$$

In either case let $W_S$ be the rational span of differences of rows of equal color. Choose its basis from those differences.

Here are uniform bounds, including the effect of later operations on a child test. Each chosen row is an integer combination of at most $D^n$ product rows with coefficients of absolute value less than $2^n$. Its coefficient sum in absolute value is at most $2^{an}$. Iteration therefore bounds the entry magnitudes by $2^{an s(S)}$ where $s(S)$ is the number of nodes at and below $S$. This estimate also holds for candidates before differencing. In particular the magnitude of any pairing with a real unit vector is at most $2^{(l+1)an}$. The number of bins per pairing is at most

$$
                     2^{(l+1)an+h_*+bn+2}.
$$

The residue construction uses $2^{h_*+c_0 n}$ colors per pairing. In either case the total number of colors is at most $2^{(Cn+h_*)r_S}$.

A largest color class therefore has size at least $2^{nu-(Cn+h_*)r_S}$. In the coefficient box an affine subspace of dimension $v$ contains at most $2^{nv}$ points, by projection to independent coordinates. All members of the class belong to one translate of $W_S$. Thus

$$
               \dim B_S-\dim W_S\le (C+h_*/n)r_S .                  \tag{5}
$$

The real orthonormal bases affect only the colors, never the field of the final row space.

## 4. The top pairing

Take the product of the bases at maximal nodes and all remaining coordinate bases, and consider one resulting row $w$. Every entry has absolute value at most $2^{anl}$. For any $S$, expanding the operations strictly above $S$ and all the disjoint branches expresses $w$ as an integer combination of rows of the form

$$
                  v_S\otimes e,\qquad
      v_S\text{ a chosen difference at } S,\quad
      e\text{ a complementary coordinate row}.
$$

The total absolute coefficient sum is at most $2^{anl}$. Indeed stop expanding when the factor at $S$ is reached, and use the preceding $2^{an}$ bound at each expanded node. Products multiply the bounds and sums use the triangle inequality. In particular neither inversion nor division is used in propagating a test.

In the integral case, the chosen congruences and the lattice conclusion of §2 give $\langle w,P_S\rangle\in 2^{c_0 n}\mathbb Z$ for each $S$. Hence $\langle w,X^{\otimes n}\rangle$ differs from a multiple of $2^{c_0n}$ by at most $D^n2^{anl-cn}\le1/4$. This pairing is itself integral.

In the real case the expansion shows that every coordinate of the orthogonal projection of $w$ onto $\widetilde U_S\otimes V_{S^c}$ in the indicated orthonormal product basis has absolute value at most $2^{anl}\delta$. There are at most $D^n$ coordinates. Combining with (4) gives

$$
      \sum_S|\langle w,P_S\rangle|
          \le lD^n2^{anl}\delta\,2^{h_*}\le 1/4 .
$$

The low error contributes at most $1/4$ again. Thus in both cases $\langle w,X^{\otimes n}\rangle$ equals a multiple of $2^{c_0n}$. Its absolute value is bounded by $D^n 2^{anl} M^n<2^{c_0n}$, so the pairing vanishes.

The product row space at the top therefore annihilates the target. As in note A, Lemma 1, write $W_S^\perp=B_S^\perp+(B_S\cap W_S^\perp)$ over $\mathbb Q$. Iterating the orthogonal-complement identity for a tensor product shows that the target is covered by $B_S\cap W_S^\perp$ on the respective shores. Their dimensions satisfy (5), proving Theorem 1. $\square$

## 5. Consequences for distinct arithmetic orders

Use the copy-exponent convention of note A. Thus $J$ counts images of $Y^{\otimes n}$ and slack is allowed at every sufficiently large power, at every fixed positive integral precision. Keep $X,Y$ integral for now. Define the following exponents using arbitrary rational local maps.

- $e_{\mathrm{div}}$ allows only the high error, with no size bounds. At exponent zero this is [E, Def. 8.3].
- $e_{\mathrm{small}}$ allows only the low error, again with no size bounds.
- $e_{*,h}$ allows both errors but asks only for $h_*(P)\le K h(n)$, where $K$ may depend on the precision and slack. Assume $h(n)\ge n$ and $\log h(n)/n\to\rho<\infty$.

**Theorem 2.** For any noncrossing upper quantum functional $F^\theta$ of note A,

$$
 \log\frac{F^\theta(X)}{F^\theta(Y)}
       \ \le\ \min\{e_{\mathrm{div}},\ e_{\mathrm{small}},\ e_{*,h}+\rho\}.      \tag{6}
$$

There is also a simultaneous finite transfer: for each tuple $\lambda$ present for $X$ at $n$, at sufficiently high fixed precision one tuple $\mu$ is present for $Y$ at the same $n$ with

$$
        d_{\mu_S}\ge
        \frac{d_{\lambda_S}}{J\,Q(n)(C+h_*(P)/n)}
                \qquad\text{for all }S\in\mathcal B,                \tag{7}
$$

where $Q$ is bounded polynomially in $n$ at fixed formats.

*Proof.* Use the argument of note A, §4, with

$$
     Q(n)=2(2+\lceil n\log D\rceil)^l
                (n+1)^{D'+(D')^2},\qquad D'=\prod_i a'_i ,
$$

where $a'_i$ denotes the supply dimension on site $i$. If (7) fails, each joint supply component fails the proposed rank threshold at some node. At each node take the span of the images of all the offending single isotypic spaces under the $J$ maps on that shore. The dimension bound of note A shows that these spaces cover $P$ with budgets strictly smaller than

$$
      \frac{d_{\lambda_S}}{2(2+\lceil n\log D\rceil)^l(C+h_*(P)/n)}
$$

at every node. Theorem 1 contradicts note A, Lemma 2, applied to $X^{\otimes n}$. No height bound on generators of these spaces enters. As in (9) of note A, bound the price of the target by the largest weighted product of its present Specht dimensions times a polynomial. Transfer that entire tuple by (7). The logarithm of $C+h_*(P)/n$ divided by $n$ has limsup at most $\rho$ in the third case and tends to zero in the first two. This proves (6). $\square$

**Corollary 3.** In each of the following ranges,

$$
 \begin{aligned}
    e_{\mathrm{div}}=e_{\mathrm{small}}=e_{\mathrm M}&=e_{\mathrm{ex}},\\
    e_{*,h}&=\max\{0,e_{\mathrm{ex}}-\rho\}.                          \tag{8}
 \end{aligned}
$$

1. Both tensors belong to the semiring generated by the standard $W_k$ and the unit, in any order $k\ge3$.
2. The supply is tight on three sites and the target is a sum of pair blocks as in note E, Theorem 1.
3. Both tensors belong to the two-generator semiring of note E, Theorem 5.
4. The target is a star, with arbitrary nonzero supply, in any order. This includes targets satisfying (3) of note G.

In addition, for the small-rank supplies of note A, Theorem D, the three zero-rate comparisons (divisibility only, real error only, both with subexponential smaller bit bound) coincide with ordinary asymptotic restriction for arbitrary targets.

*Proof.* In the first three ranges the quantum tests used in notes A and E to lower-bound the copy exponent are now available from (6). They give $e_{\mathrm{ex}}$ as the required lower bound on each of the three quantities on the right of (6), allowing for nonnegativity. The low-rank supply test uses just single cuts and the corresponding singleton quantum tests for the diagonal against $W$.

For the fourth range take the single center cut, with center rank $D_0$ of the target and leaf support dimensions $d_i$, so $D_0=\prod d_i$. First compress the leaf output spaces to these support dimensions using fixed rational maps that preserve the center rank of the target. To keep the hypotheses of Theorem 1, clear these fixed maps to integer matrices before tensoring. This can increase the required precision rate and $\log\max(1,\|P\|_\infty)$ by a fixed constant and $O(n)$ respectively. It does not increase the common denominator. Now the compressed $P'$ has center rank at most $J R_n$ with $R_n$ as in note G, §3. Theorem 1 gives

$$
                  D_0^n\le (C+h_*(P')/n)\,J R_n .
$$

Formula (5) of note G yields the lower bound for this range. Here one may start at precision $c$ larger by a constant to absorb the norm growth in the leaf maps. There is no need to invert a large matrix on the error.

In all ranges exact images are allowed for either one-error definition. The upper bound for $e_{*,h}$ follows from note I, Theorem 1: dyadic maps at bit height $K h(n)$ have product images with common denominator dividing $2^{k\lceil Kh(n)\rceil}$ for integral supply. The upper bound for the last zero-rate assertion also follows directly by choosing exact images, whose sum is the integral target. $\square$

The claims extend to nonzero rational input representatives. For necessity clear the target by an integer $d>0$. Multiplication by $d^n$ preserves the high error and increases the low error by a fixed exponential factor, handled by asking for higher precision. The additional cost in the smaller of the two bit bounds is at most $n\log d$. Nonzero scalar changes on the supply can be absorbed in rational maps. For sufficiency for the two one-error comparisons use exact images of the original rational target. For the both-error upper bound use the rational version of note I, with at most an additional $O(n)$ denominator cost from the supply.

### 5.1. One error and one star at a fixed power

The divisibility-only case for a standard star is even simpler. If the identity target has size $N$ and $I_N=P+2^{cn}Z$ at a positive precision, then $P$ is integral with determinant odd. Inverting $P$ on the center gives an exact expression with the **same** $J$ images at the same power. With the low error alone and $c$ so large that $N2^{-cn}<1$, the row-sum norm of the perturbation is less than one, with the same consequence. This does not explain the case with both errors and motivates the stronger test in Theorem 1.

## 6. Checks and limits

The script onesided.py uses nested cuts and an integral tensor in a sum of two spaces for which the original integral generating columns together span a nonsaturated lattice. It checks why clearing the final denominator alone in a given decomposition is insufficient. It then checks the integral splitting and a distinct orthogonal splitting. The row tests include both large coefficients with a small common denominator and very fine rational denominators with bounded magnitude.

The general comparison between [E, Def. 8.3] and the arithmetic preorder remains open here. Theorem 1 does not give a simultaneous budget on crossing cuts. Note D on total partition rank has separate hypotheses. In particular it is not being applied to the height-free setting.

## References

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=48), Definition 8.3, the comparison following it, and [Remark B.1(c)](https://arxiv.org/pdf/2612.39031v1#page=72). The one-cut flattening obstruction for a single error is already there.
- [G] David Gehring, [Two cases of Eto's Question 4.7](https://hexagonmath.org/pdf/2612.06053), §3 for the short-row idea.
- [VZ] Vrana and Zuiddam, [The asymptotic spectrum of tensors is connected](https://arxiv.org/pdf/2611.34664#page=49), Theorem 6.8.
- Orchard notes A, E, G and I in this volume, as referenced above.
