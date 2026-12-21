# Sharp wire-price bounds for the line graph of a cubic bridge

[Orchard](../../README.md) · [中文证明](proof.zh-CN.md) · [Certificates](certificates/) · [Lean](lean/OrchardETG.lean)

**Orchard contributors · Research preprint · 21 December 2026**

## 1. Problem and result

Subdivide one edge of a complete graph on four vertices. Make two copies and join the subdivision vertices by a bridge. Call the resulting simple cubic graph $X$ and its line graph $G$. A vertex of $G$ is an edge of $X$. Two vertices of $G$ are adjacent if the two edges share an endpoint.

Tomar [§8.6, p. 50](https://hexagonmath.org/pdf/2612.00226v8#page=50) singled out this example, with grouping value $64/3$. In [§10.2, p. 83](https://hexagonmath.org/pdf/2612.00226v8#page=83) he reports the lack of exact exponents for class-two cubic graphs beyond Petersen. Lepiarz [§4, pp. 3–4](https://hexagonmath.org/pdf/2612.02049v1#page=3) bounded each of the two five-star pieces by $107/10$. This left an interval of width $107/5-64/3=1/15$. The exact Petersen theorem of [Bronder](https://hexagonmath.org/pdf/2612.03183v1) concerns a different graph. We adapt his split inequality and quadratic certification method to the five-star piece. The local numbering comes from Lepiarz.

Let $d$ be a symmetric nonnegative real pseudometric on a finite set, with zero diagonal. Different sites can have distance zero. Call it **admissible** if it satisfies Ptolemy's inequality for all choices of indices and the mass inequality for all nonnegative real weights.

$$
d_{ab}d_{ce}\le d_{ac}d_{be}+d_{ae}d_{bc},
\qquad
Q_d(w)=\left(\sum_i w_i\right)^2-4\sum_{i<j}w_iw_jd_{ij}\ge0.
$$

Equivalently the second condition is $C(d)\le1$, where $C(d)=4\max_{w\ge0,\sum w_i=1}\sum_{i<j}w_iw_jd_{ij}$. In particular $0\le d_{ij}\le1$. Write $\kappa_P$ for the maximum edge sum over admissible pseudometrics. This equals the supremum of the edge sum divided by $C(d)$ over nonzero Ptolemaic pseudometrics. Use $\kappa$ for the same problem with distances induced in CAT(0) spaces. Such distances satisfy Ptolemy's inequality, as recalled in [Tomar, Proposition 8.4](https://hexagonmath.org/pdf/2612.00226v8#page=33).

**Theorem 1.** For $G$, the plane, CAT(0) and Ptolemaic maxima all equal **$64/3$**. Exactly **100** labelled distance matrices attain the normalized maximum. They form six orbits under graph automorphisms.

More generally, take $m\ge1$ copies of the graph $H$ below, identify their port 7, and make no other identifications or additions. Write $G_m$ for this graph, so that $G_2=G$. The same three maxima are $32m/3$. There are exactly $10^m$ labelled maximizing matrices. With $\Delta=32m/3-\sum_{ij\in E(G_m)}d_{ij}$, some single maximizing matrix $d^*$ satisfies

$$
\max_{i,j}|d_{ij}-d^*_{ij}|\le256\sqrt{\Delta}.
$$

The exponent $1/2$ cannot be increased even for $G_2$. The constant 256 is only a sufficient one. For $m>2$ no claim is made that these graphs are line graphs of cubic graphs.

**Corollary 2, conditional.** Under (H1), (H3), (H5), (H6) and (H13) in [Tomar, Theorem C and §8.1](https://hexagonmath.org/pdf/2612.00226v8#page=32), the graph tensor with dimension $n\ge2$ on every wire has asymptotic rank $n^{32m/3}$. Over infinite fields (H3) is unnecessary. In particular $\tau(G)=64/3$. The assumption-free metric result and the conditional tensor consequence have different proof boundaries. See §7.

## 2. A local witness

The graph $X$ has ten vertices and fifteen edges. A proper three-edge-colouring would use each colour five times on one side, counting incidences. Internal edges count twice. Only the bridge contributes an odd count, so three odd counts are impossible. A fourth colour suffices, for example by changing edge 0 to a fourth colour in both halves of the drawing.

![A cubic bridge with both halves labelled AABBACCC, and a triangle of sides 2/3, 2/3 and 8/9.](bridge.svg)

Each original vertex contributes a triangle to $G$. These triangles partition its 30 edges since $X$ is simple. On either side, the seven internal edges and the bridge give eight sites, numbered 0 through 7. The graph $H$ is the union of the following five triangles, with 7 the port.

$$
345,\qquad246,\qquad125,\qquad036,\qquad017.
$$

Only site 7 is common to both pieces. Restriction preserves admissibility by extending the weights by zero. In the picture a circle means $A$, a diamond $B$ and a square $C$.

There is a short route to the candidate. For the partition in the drawing let $p=AB$, $q=AC$, $r=BC$, initially unknown. There are four $AB$, six $AC$, four $BC$ and one $AA$ edges. The sum is $S=4p+6q+4r$. Then

$$
Q_d(3,2,3)=64-6S.
$$

Thus $S\le32/3$ on this partition. At equality all three positive masses can be varied in either direction, so the three partial derivatives vanish. This gives $2p+3q=3p+3r=3q+2r=4$ and hence $p=r=2/3$, $q=8/9$. The open step is to rule out every other placement, including eight distinct sites.

Place each site at one of

$$
A=(-4/9,0),\quad B=(0,2\sqrt 5/9),\quad C=(4/9,0).
$$

Thus $AB=BC=2/3$ and $AC=8/9$. This is Euclidean. The mass inequality follows on collecting class masses $a,b,c$ from

$$
9Q_d=(-a+3b-c)^2+8(a-c)^2.
$$

The ratio $3:2:3$ is tight. Every word below is in site order and ends in $C$. Each has three $A$'s, two $B$'s and three $C$'s. The edge counts $(AA,AB,AC,BC)$ are $(1,4,6,4)$, giving $8\cdot(2/3)+6\cdot(8/9)=32/3$.

| Index | Word | Index | Word |
|---:|:---|---:|:---|
| 0 | AABBACCC | 5 | ABCCBAAC |
| 1 | AACCABBC | 6 | BAAABCCC |
| 2 | ABAABCCC | 7 | BABAACCC |
| 3 | ABABACCC | 8 | BACCABAC |
| 4 | ABCCAABC | 9 | BACCBAAC |

One way to find the table is to score all $3^8$ words, then remove the $A,C$ exchange by demanding $C$ at 7. This supplies candidates. We now bound all real admissible matrices, with no prior assumption on the number of distinct points.

## 3. Three local certificates

Put $x_{ij}=9d_{ij}$, let $F$ sum the 15 edge coordinates of $H$, and write $g=96-F$. The ambient vector has 28 entries, one per unordered pair, including nonedges. Let $c_j$ be the scaled vector of word $j$, with entries in $\{0,6,8\}$. Each squared norm is $12\cdot36+9\cdot64=1008$. Choose a closest $c=c_i$ in the ordinary coordinate space. The region inequalities are

$$
v_j=\|x-c_j\|^2-\|x-c\|^2=2(c-c_j)\cdot x\ge0 .
$$

This is a partition for the calculation. It imposes no Euclidean embedding on $d$. Ties cause no difficulty. The four permutations of sites in image notation are $01234567$, $10654327$, $10324657$, $01564237$. They preserve the triangles and permute the centers. The orbits are $\{0,1\}$, $\{2,5,6,9\}$, $\{3,4,7,8\}$. It suffices to check indices 0, 2 and 3.

Define $q(w)=9Q_d(w)=9(\sum w_i)^2-4\sum_{i<j}w_iw_jx_{ij}$. Each certificate is a JSON object of positive integer weights. The exact decoding is as follows.

| Key | Polynomial |
|---|---|
| `1`, `dij`, `uij` | $1$, $x_{ij}$, $9-x_{ij}$ |
| `tijk` | $x_{ij}+x_{jk}-x_{ik}$ |
| `eijk` | $81-4(x_{ij}+x_{ik}+x_{jk})$, from three unit masses |
| `m` followed by eight digits | $q(w)$, one digit per site |
| `vj` | $v_j$ above |
| `a*b` | Product of the two indicated affine forms |
| `q` followed by eight digits | Standalone $q(w)$ |
| `pabce` | $x_{ac}x_{be}+x_{ae}x_{bc}-x_{ab}x_{ce}$ |
| `s` followed by sixteen digits | Split row below, first eight digits for $r$, last eight for $s$ |
| `bads*a` | Special multiplier key. Add its weight times $a$ to $D(x)$ on the left |

For the split row set $u=q(r),v=q(s),w=q(r+s)$. [Bronder, Lemma 4.1](https://hexagonmath.org/pdf/2612.03183v1#page=7) gives $P=2(u+v)w-(u-v)^2\ge0$. Here is a proof without square roots.

$$
2(u+v)P=q((u+3v)r+(3u+v)s)+(u-v)^2w.
$$

Expand the quadratic on the right. All weights are nonnegative and the case $u+v=0$ is immediate. The two supports need not be disjoint.

For clarity, `bads` stands for $F-96$ on the search side. **Its sign is never assumed.** All ordinary rows $P_j$ are nonnegative in the chosen region. Each $D$ contains a strictly positive constant from `bads*1` and nonnegative terms. For the following integer bounds $U$, the exact identities have the form

$$
gD=\sum_j w_jP_j+\frac12(x-c)^\mathsf{T}B(x-c),
\qquad
0<D\le U\le25w_\mu,\qquad 5184B-2U I\succ0. \tag{1}
$$

Here $\mu=(1,\ldots,1)$ and $w_\mu$ is the coefficient of `q11111111`. Bounds for multiplier factors $1,d,u,t,e,v$ are $1,9,9,18,81,2592$ respectively. The last uses $v_j\le2c\cdot x\le18(12\cdot6+9\cdot8)$. Summing the weighted bounds defines $U$.

| Cell | Multiplier terms | Other rows | $U$ | $w_\mu$ |
|---|---:|---:|---:|---:|
| [0](certificates/0.json) | 16 | 182 | 13757431525415424 | 946855929051648 |
| [2](certificates/2.json) | 14 | 191 | 128433468896253480960 | 7244990483372433792 |
| [3](certificates/3.json) | 15 | 201 | 148412825607720960 | 6802007804317440 |

In particular $g\ge0$. With $Y=\|x-c\|^2$, (1) gives

$$
Y\le5184g,\qquad q(\mu)\le25g. \tag{2}
$$

Indeed $UY\le5184gD$ and $w_\mu q(\mu)\le gD$. Equality $g=0$ forces $x=c$. All ten centers attain it by §2.

## 4. How to audit the finite calculation

The three JSON objects are part of the proof. Here are three ways to check them. No floating-point tolerance enters (1).

1. [Coefficient expansion](verify.py). Form $R=gD-\sum_jw_jP_j$ and write $R=(1,x)^\mathsf{T}M(1,x)/2$ by doubling diagonal coefficients and mirroring off-diagonal ones. Check $M(1,c)^\mathsf{T}=0$. The lower block $B$ then gives (1). Test $B$ and $5184B-2U I$ using fraction-free symmetric elimination. Each leading determinant is positive. The verifier checks exact division at every step and refuses repeated JSON keys.
2. [Evaluation and interpolation](crosscheck.py). Reconstruct the graph and the table from scratch, using the reverse coordinate order. Evaluate $R$ at $c,c\pm e_i,c+e_i+e_j$ for $i<j$. The 435 values determine the entire quadratic. Reverse rational Schur complements test both matrices. This program imports no code from the first verifier.
3. [Lean](lean/). The [generator](render_lean.py) represents $5184B-2U I$ by integer squares. It rounds a triangular factor with a diagonal reserve. The remaining diagonally dominant matrix is a sum of axis squares and $(y_i\pm y_j)^2$ for $y=x-c$. Each file has 434 squares. Lean only needs nonnegativity here, since $U>0$. It checks the identity after multiplication by 10368, independently of the factorization algorithm.

For the last step, index a constant by 0 and the pairs by slots 1 through 28. For each product $wab$ of linear forms, encode both orders of its monomials at positions $i+32j$ and $j+32i$. The integers use radix $2^{128}$. The sum of absolute coefficients is checked to be strictly smaller than the radix, and the packed integer must vanish. Its lowest digit is then a multiple of the radix of magnitude less than the radix, hence zero. Induction after removing that digit proves the polynomial identity for all real evaluations. [Algebra.lean](lean/Algebra.lean) proves this implication. Each finite equality is checked by kernel reduction.

For discovery, we retained constraints tight at a proposed center, products with nonnegative linear factors, and multiples of $F-96$. A semidefinite separation search found nonnegative coefficients with zero first derivative and a definite quadratic remainder. Reweighting dropped small terms. Rational elimination on independent gradient coordinates restored exact stationarity after rounding. Solver output can be discarded once the integer identities are available.

## 5. Why there are no free cross distances

Assume two pieces are tight. Write $a,b,c$ for the three locations of the first and $s,t,c$ for those of the second, taking the common port for $c$. We return to unscaled distances. Zero-distance copies have identical distances to every site by the triangle inequality. Give masses $3,2,3$ to $a,b,c$. Their $Q_d$ is zero. Adding mass $\lambda$ at any site $z$ gives

$$
0\le\lambda^2+4\lambda(4-3d(a,z)-2d(b,z)-3d(c,z)).
$$

For arbitrarily small positive $\lambda$ this requires

$$
3d(a,z)+2d(b,z)+3d(c,z)\le4. \tag{3}
$$

Set $u=d(a,s)$. For $z=s$, the left side is at least $3u+2(2/3-u)+3(8/9)=4+u$, forcing $u=0$. Taking $z=t$ now gives $4+2d(b,t)\le4$. Thus the second triangle coincides with the first in the metric quotient. The same proof works for any two pieces.

Conversely any choice of words gives a single three-point pullback, hence is globally admissible. Different choices differ on a piece. The objective adds, so there are $10^m$ normalized maximizing matrices, with no additional cross distances to specify. For two pieces, the port is the only cut vertex of the line graph. Deleting it leaves two connected seven-site components. Thus automorphisms act independently on the pieces and may exchange them. The [permutation check](crosscheck.py) finds precisely the four local symmetries above. Unordered pairs of local orbits of sizes $2,4,4$ give six orbits of sizes $4,16,16,16,16,32$.

Combined with [Lepiarz's order-ten classification](https://hexagonmath.org/pdf/2612.02049v1#page=4) and [Bronder's Petersen theorem](https://hexagonmath.org/pdf/2612.03183v1#page=1), this gives a Ptolemaic deficit $45/2-64/3=7/6$ for **every simple class-two cubic graph of order ten**. For an independent finite check, [small_orders.py](small_orders.py) fixes the neighbours of vertex 0 and enumerates all 133,105 possibilities. The set of unions of three disjoint perfect matchings accounts for 131,395. The remaining 1,350 and 360 are precisely the labelled copies of the bridge and Petersen models, respectively. This does not determine the sharp uniform deficit over all orders.

## 6. Stability

We give details because closeness on the pieces alone need not imply closeness across the port.

Work in scaled distances $x=9d$. Put $R=9\sqrt{\Delta}$. The case $R=0$ is §5. The local losses $g_j=96-F_j$ satisfy $\sum_j9g_j=R^2$. For the selected centers, (2) shows that all within-piece squared deviations together sum to at most $576R^2$. Each deviation is at most $24R$ in absolute value.

Fix a piece $S$ and any site $z$. Add weight $t=R/2$ at $z$ to the eight unit weights $\mu$ on $S$. Then

$$
0\le q(\mu)+2t\left(72-2\sum_{i\in S}x_{iz}\right)+9t^2,
\quad q(\mu)\le25R^2/9 .
$$

Consequently $\sum_{i\in S}x_{iz}\le36+3R$.

Name the first piece $a,a_1,a_2$ of class $A$, $b,b_1$ of class $B$, and $c,c_1,c_2$ of class $C$, with port $c$. Name the second representatives $s,t,c$. Here $t$ now denotes a site. Let $u=x_{as}$ and $v=x_{bt}$. Applying the last sum bound at $s$ and using the triangle inequality yields

$$
u \le 3R+x_{aa_1}+x_{aa_2}+(6-x_{ab})+(6-x_{ab_1})
+x_{cc_1}+x_{cc_2}+3(8-x_{cs}).
$$

Indeed the three class sums are bounded below by $3u-x_{aa_1}-x_{aa_2}$, $x_{ab}+x_{ab_1}-2u$, and $3x_{cs}-x_{cc_1}-x_{cc_2}$. The seven deviations on the right are distinct within-piece coordinates. The squared coefficient norm is $15$, so their weighted sum is at most $24\sqrt{15}R\le93R$. Hence $u\le96R$.

At $t$ use $x_{at}\ge x_{st}-u$ to get

$$
2v \le 3R+3u+x_{aa_1}+x_{aa_2}+x_{bb_1}+x_{cc_1}+x_{cc_2}
+3(6-x_{st})+3(6-x_{ct}).
$$

The squared coefficient norm is $23$, so $2v\le(3+288+116)R$ and $v\le204R$. For any cross pair, replace the second site by its representative and then by the matching representative of the first piece. These moves cost at most $24R+204R$. The remaining local discrepancy costs at most $24R$. Division by nine gives the stated bound, with slack. The matrix built from the selected words works for every pair at once.

For sharpness, keep word 0 on both sides and use the triangle with $AB=BC=z=2/3+h$, $AC=4z(1-z)$ for $0<h\le1/12$. It is Euclidean. The class-mass polynomial is

$$
Q_d=(b+(1-2z)(a+c))^2+4z(1-z)(a-c)^2.
$$

The weights $a=c=1/(4z)$, $b=1-1/(2z)$ attain equality. The total is $16z+48z(1-z)=64/3-48h^2$. Every optimizer has entries in $\{0,2/3,8/9\}$. An $AB$ entry has moved at least $h$ from this set. An exponent larger than $1/2$ is therefore impossible even at fixed order.

## 7. Tensor consequence and the role of Euclidean geometry

Let $T(K,n)$ be the tensor product of one dimension-$n$ identity wire per edge of $K$, with equal-site factors grouped. Its asymptotic rank is the limit of the $k$th roots of the ranks of its $k$th powers. By spectral duality and multiplicativity, [Tomar (23)](https://hexagonmath.org/pdf/2612.00226v8#page=31),

$$
\widetilde R(T(K,n))=n^{\tau(K)},\qquad
\tau(K)=\max_F\sum_{ij\in E(K)}d_F(i,j),
\qquad d_F(i,j)=\log_2 F(E_{ij}(2)).
$$

[OpenAI, §2.2, Corollary 3.4 and Theorem 4.3](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) supply the price calculus, geodesic extension and curvature argument. Under (H1), (H5), (H6) the metric quotient embeds with its prices into a complete CAT(0) spectral space. Zhou's mass bound, [Tomar Theorem 8.3 and Appendix C](https://hexagonmath.org/pdf/2612.00226v8#page=33), supplies $C(d_F)\le1$, using scalar extension (H3) over finite fields. Thus

$$
\tau(G_m)\le\kappa(G_m)\le\kappa_P(G_m)=32m/3.
$$

The reverse inequality uses a different construction. Group the sites by any of our words, with the same $A,B,C$ across pieces. The within-class wires contribute nonzero local vectors. The three remaining wires have dimensions $n^{4m}, n^{6m}, n^{4m}$. Grouping cannot increase asymptotic rank. In the notation of [Tomar Definition 8.1 and Proposition 8.2](https://hexagonmath.org/pdf/2612.00226v8#page=32), use only the lower half of (H13). Since $(6+4)4>6\cdot4$,

$$
\tau(G_m)\ge\omega(4m,6m,4m)
=m\frac{(4\cdot6+6\cdot4+4\cdot4)^2}{4\cdot4\cdot6\cdot4}
=32m/3.
$$

The external rectangular formula is essential to this argument. A picture alone would give an incorrect normalization if used to assert spectral attainment. The three points in §2 have $C(d)=1$ but half-perimeter $10/9$. OpenAI's Theorem 1.1 normalizes the price of a shared bit on a flat by mean width. Applying that theorem directly to this triangle would divide the distances by $10/9$.

## 8. Scope and provenance

The mathematical input is specified by the five triples, three JSON dictionaries and the row rules above. [Verification instructions](README.md#verification) separate finite computations, Lean kernel replay, and the external tensor results. Lean treats arbitrary sets with a scaled real pseudometric and a nonnegative kernel on every finite list of nonnegative real weights. The special case of two pieces has $1+2\cdot7=15$ sites. The scaled kernel is $9-2x_{ij}$, and the objective divides the sum by 9. The formal statements cover the extremum, the classification and count, the family, the uniform error bound and the perturbations. The graph interpretation, the six automorphism orbits, literature priority and the spectral implications require separate review.

The search, programs, formalization and manuscript were produced with the same AI assistant. Two implementations and a replay with the same kernel are technical checks. Independent review remains necessary. See [source notes](sources.zh-CN.md) for version checks and [NOTICE](../../NOTICE.md) for attribution and licensing.
