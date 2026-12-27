# The exact exchange rate between copies and dyadic height

**Orchard · Research note I · 28 December 2026 (UTC+8)**<br>
A proposed quantitative refinement of Eto's Remark B.1(c). It holds for every pair of rational tensors and uses both errors of the arithmetic preorder. It does not assume the answer to Question 4.13. All logarithms in this note are binary.

## 1. The transition and a single-image characterization

Let $X,Y$ be nonzero rational tensors on the same $k\ge2$ sites, with fixed positive finite formats. A dyadic number has height at most $H$ if both its absolute value and its reduced positive denominator are at most $2^H$. Thus the height counts bits, up to a constant factor. A power groups the $n$ copies of each site together. For a height envelope $h(n)\ge n$ let $e_h(X,Y)$ be the infimum of $\gamma\ge0$ with the following property.

For each $\varepsilon>0$ and positive integer $c$ there is a constant $K$ such that at all sufficiently large $n$ one has

$$
  X^{\otimes n} = P+2^{cn}Z+L,\qquad
  P=\sum_{j=1}^J\left(\bigotimes_{i=1}^k A_{ij}\right)Y^{\otimes n},        \tag{1}
$$

where $1\le J\le 2^{(\gamma+\varepsilon)n}$, $Z$ is integral, $\|L\|_\infty\le 2^{-cn}$ and every $A_{ij}$ is dyadic of entry heights at most $K h(n)$. Both errors are permitted at every coordinate of (1). The case $h(n)=n$ is denoted $e_{\rm M}$. At exponent zero this is [E, Def. 4.1]. An infimum exponent is feasible by splitting the slack. Finiteness follows by expanding $X^{\otimes n}$ in coordinate vectors, restricting to a single nonzero entry of $Y^{\otimes n}$ and rounding the resulting scalars to exponential precision. This needs only exponential copy count and linear height.

**Theorem 1.** If $\lim_n n^{-1}\log h(n)=\rho\in[0,\infty)$, then

$$
                 e_h(X,Y)=\max\{0,e_{\rm M}(X,Y)-\rho\}.                \tag{2}
$$

In particular every subexponential bit envelope $h(n)\ge n$ gives exactly the original arithmetic preorder. A budget of $2^{\rho n+o(n)}$ bits with $\rho>e_{\rm M}(X,Y)$ permits **one** product image, at every fixed precision and all sufficiently large powers. If the limit is infinite, one image also suffices. At equality of the two rates, (2) promises exponent zero and does not promise one image for the specified envelope.

**Theorem 2.** Let $b(n,c)$ be the least nonnegative integer height at which (1) holds with $J=1$, without any bound on $K$. Then

$$
    e_{\rm M}(X,Y)=\sup_{c\ge1}\ \limsup_{n\to\infty}
                           \frac{\log(1+b(n,c))}{n}.                 \tag{3}
$$

In particular $X\preceq_{\rm M}Y$ if and only if for every fixed precision one product image suffices at bit height $2^{o(n)}$ (as an upper bound). The word “one” counts summands, not tensor powers.

The rank-one collapse with unrestricted height is already in [E, p. 72]. The statements here locate its threshold. For example, for a binary matrix identity from a single nonzero scalar the original copy exponent is 1. Thus at $h(n)=2^{\rho n}$ for $\rho>0$, up to changing finitely many values to meet $h(n)\ge n$, the exact exponent is $(1-\rho)_+$. For the unequal three-site example of note G, §4.1, replace 1 by $1-h_2(1-2/\log 7)$, where $h_2$ is binary entropy. This is about $0.134418016147$. These examples use (2) and separate determinations of the starting exponent.

## 2. Integral supply and error accounting

Write $\|T\|_\infty$ for the largest absolute entry and $\|T\|_1$ for the sum of absolute entries. For products of matrices bounded entrywise by $B\ge1$ before and after rounding, changing each entry by at most $\eta$ changes each coordinate of the sum of $J$ images by at most

$$
                       J k\eta B^{k-1}\|Y\|_1^n .                     \tag{4}
$$

Indeed telescope each product of $k$ entries, then use the triangle inequality and the fact that the sum of absolute entries of a tensor power is multiplicative.

We may take $Y$ integral. Here are details since the packing step will use exact divisibility. Replace $Y$ by $Y'=dY$ for a fixed positive integer $d$ clearing its denominators. Passing from $Y'$ to $Y$ just multiplies one site's matrices by $d^n$. In the other direction divide one site's matrices by $d^n$ and round just those matrices dyadically. Starting at precision $c+1$, height $H$ and $J$ summands, it suffices to round at bit precision

$$
              O_k(H+(c+1)n+n\log(1+\|Y'\|_1)+\log(1+J)).
$$

This follows from (4) with $B=2^H+1$ and error allowance $2^{-(c+1)n}$. It gives precision $c$ without changing the summand count, since two errors of size $2^{-(c+1)n}$ together fit inside $2^{-cn}$ for $n\ge1$. A multiple of $2^{(c+1)n}$ is also a multiple of $2^{cn}$. This proves invariance of both exponents. For $J=1$, the bound on the new bit height is $O_{c,Y,k}(H+n)$, so the right side of (3) is likewise unchanged after taking the supremum over $c$. There is no need to change the target.

## 3. Expanding long coefficients into short ones

**Lemma 3 (unpacking).** Suppose $Y$ is integral. Given (1) at precision $c+1$, with integer bit height $H\ge0$, it can be realized at precision $c$ with at most

$$
                  2^{k-1}(2kH+1)J                                   \tag{5}
$$

images of height $O_{Y,k}( (c+1)n+\log(1+H)+\log(1+J))$.

*Proof.* Expand each matrix into signed binary digits

$$
                  A_{ij}=\sum_{r=-H}^{H} 2^r D_{ij,r},
                \qquad D_{ij,r}\in\{0,1,-1\}^{\rm format}.
$$

Negative entries use the sign of the whole entry. On replacing $2$ by a variable $z$, the sum of the product images becomes a Laurent polynomial

$$
             P(z)=\sum_{r=-kH}^{kH} C_r z^r,\qquad P(2)=P.
$$

Each $C_r$ is integral with maximum absolute entry at most

$$
                 M=J(2H+1)^k\max(1,\|Y\|_1)^n .
$$

Discard all terms with $r\ge cn$. Their sum at 2 belongs to $2^{cn}\mathbb Z$ entrywise. Set $R=(c+2)n+\lceil\log M\rceil$. Discard also the terms with $r<-R$. Their absolute sum in any entry is at most $M2^{-R}\le 2^{-(c+2)n}$. Retain $r\in I=[-R,cn-1]\cap[-kH,kH]\cap\mathbb Z$.

Take $N=2kH+1$ and a primitive $N$-th root of unity $\omega$. The identity

$$
       \sum_{r\in I}2^r C_r
         =\sum_{a=0}^{N-1}\lambda_a P(\omega^a),\qquad
                 \lambda_a=N^{-1}\sum_{r\in I}2^r\omega^{-ar}           \tag{6}
$$

is finite Fourier inversion. Two exponents of the Laurent polynomial are congruent modulo $N$ only if equal. Also $|\lambda_a|\le 2^{cn}$, by summing the geometric series, and each evaluated matrix has absolute entries at most $2H+1$.

Absorb $\lambda_a$ at one site. The left hand side of (6) is real. Taking real parts on the right, each complex product gives at most $2^{k-1}$ real product images: choose the imaginary factors in an even subset of the sites and put the resulting sign on one factor. This gives (5) with real entries bounded by $B_0=2^{cn}(2H+1)$. Finally round every entry to a dyadic number at bit precision $p$, where

$$
 p=(c+2)n+\left\lceil
    \log\big(2^{k-1}NJk(B_0+1)^{k-1}\max(1,\|Y\|_1)^n\big)
                                 \right\rceil .
$$

By (4) this costs at most $2^{-(c+2)n}$. The height is at most the larger of $p$ and $\lceil\log(B_0+1)\rceil$. Together with the original low error and the discarded tail, the low error is at most

$$
           2^{-(c+1)n}+2\cdot 2^{-(c+2)n}\le 2^{-cn}.
$$

All large discarded digits were placed in the high error **before** rounding. No complex coefficient is used in the resulting comparison. $\square$

Taking logarithms of (5) and dividing by $n$ gives $e_{\rm M}\le e_h+\rho$, because $\log(1+H)=O(n)$ in Theorem 1. Applying (5) instead with $J=1$ and $H=b(n,c+1)$ proves the inequality from left to right in (3) if its right side is finite. For this application, at each fixed precision the limsup controls all sufficiently large powers. We have not interchanged the supremum and the limsup.
## 4. Packing many images into one

**Lemma 4 (selectors).** For each fixed $k\ge2$ and $m\ge1$ there exist $m$ distinct integers in $[0,R_m]$, with

$$
          \log(1+R_m)\le \log m+O_k(\sqrt{\log(2m)}),
$$

such that among them the equation $s_1+\cdots+s_{k-1}=(k-1)s_k$ implies $s_1=\cdots=s_k$.

*Proof.* For $m=1$ use $\{0\}$. For $m>1$ let $L=\log m$, $d=\lceil\sqrt L\rceil+3$ and $q=\lceil(2dm)^{1/(d-2)}\rceil$. Group the words in $\{0,\ldots,q-1\}^d$ by their squared Euclidean norm. There are at most $2dq^2$ groups, so one contains at least $q^{d-2}/(2d)\ge m$ words. Read these words as nonnegative integers in base $kq$. Neither side of the equation has a carry, so a solution gives the same averaging identity for the vectors. Equality in strict convexity of squared norm forces all vectors equal. The logarithm of $(kq)^d$ is at most

$$
          d\log(2k)+\frac{d}{d-2}\log(2dm)
                         = L+O_k(\sqrt{L+1}).
$$

This is the classical sphere argument for average-free sets. $\square$

**Lemma 5 (packing).** For integral $Y$, start with precision $c+1$, $J\ge1$ product images and integral bit height bound $H$. For any $m\ge1$, there is an expression at precision $c$ using at most $\lceil J/m\rceil$ images and bit height at most

$$
          H+(k-1)BR_m+\lceil\log m\rceil+1,                         \tag{7}
$$

where

$$
  B=(c+1)n+kH+
       \left\lceil\log\big(J^k\max(1,\|Y\|_1)^n\big)\right\rceil+1.
$$

*Proof.* Partition the $J$ summands into batches of size at most $m$. Within each batch give its summands distinct selectors $s_j$ from Lemma 4. Form a single tuple of matrices with entries obtained by addition,

$$
       A_i'=\sum_j 2^{B s_j}A_{ij}\quad(i<k),\qquad
       A_k'=\sum_j 2^{-B(k-1)s_j}A_{kj}.
$$

All are dyadic and satisfy (7) since a common denominator is bounded by $2^{H+(k-1)BR_m}$. Their product image expands into terms indexed by $j_1,\ldots,j_k$, weighted by $2^{B\Delta}$ where $\Delta=s_{j_1}+\cdots+s_{j_{k-1}}-(k-1)s_{j_k}$. The terms with $\Delta=0$ are exactly the intended images, by Lemma 4.

For $\Delta\ge1$ each coordinate is divisible by $2^{B-kH}$, hence by $2^{cn}$. This uses integrality of $Y$. For $\Delta\le-1$ the total absolute contribution over **all** batches, in every coordinate, is bounded by

$$
             J^k\,2^{kH-B}\max(1,\|Y\|_1)^n\le 2^{-(c+1)n}.
$$

There are at most $J^k$ tuples even before imposing that the indices belong to the same batch. Subtract both cross-term contributions from the corresponding old errors. They fit the required bounds. $\square$

## 5. Proofs of the exchange and threshold formulas

Take a standard arithmetic conversion with $H=O(n)$, precision $c+1$ and $J\le 2^{(e_{\rm M}+\eta)n}$ for any fixed $\eta>0$. Then $B=O(n)$ in (7). If $\rho>0$ is finite, take $m=\lfloor 2^{(\rho-\eta)n}\rfloor$ for $0<\eta<\rho$. The height in (7) has logarithm at most $(\rho-\eta)n+O(\sqrt n+\log(n+1))$, eventually below $\log h(n)$. The log copy rate is at most

$$
                 \max(0,e_{\rm M}-\rho+2\eta)+o(1).
$$

If $\rho=0$ use the original conversion. For $\rho>e_{\rm M}$, including infinite $\rho$, take $\eta$ with $e_{\rm M}+\eta<\rho$ and $m=J$ instead. This proves all remaining claims of Theorem 1.

Taking $m=J$ also gives for each fixed $c$ a one-image height with

$$
           \log(1+b(n,c))\le(e_{\rm M}+\eta)n+O(\sqrt n+\log(n+1)).
$$

The constant in the error may depend on $c,\eta$ but the limiting upper bound does not. For each of the finitely many smaller powers, start with the coordinate construction in §1 and use Lemma 5 with all terms in one batch. Thus the minimum defining $b(n,c)$ exists. Taking the limsup, supremum and then $\eta\downarrow0$ proves the other half of Theorem 2. The change of representative from §2 completes both proofs.

### 5.1. A single sequence of heights and a single sequence of precisions

One can also quantify the height and precision schedules jointly. There exist positive integers $c_n\to\infty$ such that

$$
                    \limsup_n\frac{\log(1+b(n,c_n))}{n}=e_{\rm M}.
$$

Indeed for each $j\ge1$, choose a strictly increasing starting power $N_j$ beyond which $\log(1+b(n,j))/n\le e_{\rm M}+1/j$. Use $c_n=j$ between successive thresholds, and 1 before $N_1$. Conversely any sequence tending to infinity eventually dominates each fixed precision. Apply monotonicity of $b$ in $c$ and (3). This does not give polynomial bounds on how fast $N_j$ grows. In particular it leaves the polynomial-growth question in [E, Table 2] open.

## 6. A finite check and scope

For a transparent stress test use three sites, the scalar supply 1 and the diagonal with $J$ entries as target. Packing the $J$ coordinate images with selectors $s_j$ gives a single outer product whose $(i,j,k)$ entry equals $2^{B(s_i+s_j-2s_k)}$. A selector set containing a nonconstant three-term progression would leave unintended unit entries. The file height.py checks this failure, the correct selectors and the two error budgets using integer and rational operations. It also unpacks a separate small tensor with both tails present. Floating point is used only to propose dyadic factors, after which the output and error inequalities are checked over the rationals.

In Height.lean, coefficient_window proves the exact weighted inversion identity multiplied by $N$, given distinct $N$-th roots. Index its coefficients by the $N$ consecutive Laurent exponents with nodes $\omega^r$. The lemmas sphere and constant_tuples check the equal-norm averaging argument and the extraction of the intended sum given the selector property. Digit sizes, the carry-free construction, real-part conversion, rounding estimates and limiting rates are manuscript arguments.

This is a statement about allowed matrix entries and the number of product images. Large-height maps may take exponentially many bits to write down even per entry. No running-time claim is made. Removing either kind of error changes the problem: the direct packing proof uses both signs of $\Delta$. Neither formula replaces modular comparison by ordinary asymptotic restriction in general.

## References

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=20), Definition 4.1, Table 2, [Remark B.1(c)](https://arxiv.org/pdf/2612.39031v1#page=72) for unrestricted height, and Question 4.13.
- [A] OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L912-L995), §5.1, the original dyadic preorder.
- [B] Felix A. Behrend, [On sets of integers which contain no three terms in arithmetical progression](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/), Proc. Natl. Acad. Sci. USA 32 (1946), 331--332. Lemma 4 gives the needed generalization of the sphere construction directly.
