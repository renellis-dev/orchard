# Two weighted rows and a field-dependent gap on the boundary

**Orchard · Research note H · 28 December 2026 (UTC+8)**<br>
An adjacent problem on the support functionals that appear in three-site comparison. All logarithms are binary. The results here concern a single copy over the specified field.

## 1. Question and scope

Alman, Li and Pratt [ALP, Conj. 8.14] asked whether the upper and lower support functionals agree on the boundary over algebraically closed fields. Diao [D, Thm. 1] has already given a negative answer, by a $3\times8\times3$ example over every field. Diao also proves equality when the **zero-weight** factor has dimension at most two, even with that factor's ordered basis fixed [D, Thm. 9]. Here we consider a different boundary case, two rows in a **weighted** factor. The two conclusions for a prescribed flag differ.

Let $C:X\otimes Z\to Y$ be the linear map of a nonzero three-tensor over a field $K$, with $\dim X=2$, $\dim Y=m$, $\dim Z=p$. Assume $C$ is onto and both rows are active, that is,

$$
            r=\min_{0\ne x\in X}\dim C(x,Z)>0 .
$$

We write $C(x,z)$ for the bilinear evaluation. For ordered bases of $X,Y,Z$, the support consists of triples $(i,j,k)$ for which $C(x_i,z_k)$ has nonzero coordinate $j$ in the basis of $Y$. A maximal triple is one not strictly dominated in the coordinatewise product order. Use weights $\theta=(\rho,1-\rho,0)$.

For a support set $E$ put $V_\rho(E)=2^{\max_P\{\rho H(P_1)+(1-\rho)H(P_2)\}}$, where $P$ ranges over distributions on $E$. The upper functional $\zeta^\theta$ is the minimum of this value for the full support over bases. The lower functional $\zeta_\theta$ is the maximum for the maximal support over ordered bases. The standard inequality $\zeta_\theta\le\zeta^\theta$ holds over any field [ALP, §8.5]. The third index still matters in deciding maximality. Write $\zeta_{\theta,z}$ for the lower optimization with the ordered basis $z$ of $Z$ prescribed.

Define, for $1\le a\le m$,

$$
 B_\rho(a,m)=
 \begin{cases}
    a^{1-\rho}+(m-a)^{1-\rho}, & 2a<m,\\
    2^\rho m^{1-\rho}, & 2a\ge m.
 \end{cases}                                                       \tag{1}
$$

**Theorem 1 (two weighted rows).** Over every field,

$$
                \zeta_\theta(C)=\zeta^\theta(C)=B_\rho(r,m).
$$

A single triple of bases can realize both extrema for every $\rho$. The result applies after exchanging the two weighted factors. In particular a single-copy gap on an open edge requires **each** of the three singleton ranks to be at least three, by combining the theorem with [D, Thm. 9]. Diao's example shows sharpness of three for the smallest rank.

For a sharper finite statement scan the ordered basis of $Z$ from **largest** index to smallest. At a step with vector $z_k$, let

$$
 V_k=\sum_{h>k}C(X,z_h),\qquad D_k:X\to Y/V_k,\qquad
                     D_k(x)=C(x,z_k)+V_k.
$$

Write $u$ for the number of increments of rank two and $v$ for those of rank one, so $2u+v=m$. Each rank-one increment has a line kernel in $X$. Let $s$ be the largest multiplicity of such a line, taking $s=0$ if $v=0$.

**Theorem 2 (fixed flag).** With $b=u+s$,

$$
                   \zeta_{\theta,z}(C)=B_\rho(\min(r,b),m).          \tag{2}
$$

When $2r\ge m$ this gives a particularly simple criterion for balance. A maximal-support distribution with both weighted marginals uniform exists precisely if at least half the rank-one increments have the same kernel, including the case of no such increments.

We also give a tensor of format $10\times15\times3$ over the field of two elements whose lower value strictly increases on every proper field extension at every $0<\rho<1$, while the upper value stays fixed. The extension degree needed to reach the upper value can in general be arbitrarily large even with the third dimension fixed at three.

## 2. Two elementary facts

**A row bound.** If either row of a projected support can meet only $a$ of the $m$ columns and $0<a<m/2$, its value is at most $B_\rho(a,m)$. Indeed if the mass $q$ of that row is at most $a/m$, the objective is at most $\rho h(q)+(1-\rho)\log m$, increasing up to $a/m$. Here $h$ is binary entropy. For $q\ge a/m$, those $a$ columns have total mass at least $q$. The column entropy is bounded by

$$
               h(q)+q\log a+(1-q)\log(m-a)
$$

using uniformity inside the two sets and monotonicity past $a/m$. The resulting bound on the objective is

$$
                    h(q)+(1-\rho)(q\log a+(1-q)\log(m-a)).
$$

Its maximum is $\log B_\rho(a,m)$ by elementary entropy maximization. The value at $a/m$ also covers the first range. Two disjoint stars with $a$ and $m-a$ distinct columns attain this bound by giving their rows probabilities proportional to $a^{1-\rho}$ and $(m-a)^{1-\rho}$, with uniform conditional columns. For $a\ge m/2$ the second case of (1) is the unconstrained upper bound. The row bound remains true for a row meeting fewer than $a$ columns by enlarging its allowed set.

**Scanning cells.** Order the cells $(i,k)$ of the two-by-$p$ grid in any linear extension placing all strict dominators earlier. Scan $C(x_i,z_k)$, keeping a vector just when it increases the span. Number the basis of $Y$ given by the kept vectors in order of retention, starting at 1. Each kept cell gives a maximal triple. Its earlier dominators have smaller greatest output index. A later cell cannot dominate it on the two input indices. This is the greedy construction of [D, Thm. 5].

Two such orders are connected by adjacent swaps of incomparable cells. Indeed move the first cell of the desired order to the front and repeat on the suffix. Every cell it passes is incomparable by the two order requirements. In each swap the number of pivots assigned to the higher row changes by at most one. The span after the pair is unaffected, so the only nontrivial change occurs when both cell vectors are nonzero and dependent modulo the preceding span. At such a swap **both** triples with the common new output coordinate are maximal, using the basis from either order. Both vectors have that coordinate nonzero and no higher coordinate. They cannot dominate each other, and all strict cell dominators precede both. The new output coordinate can therefore be split with any desired probabilities between the two rows.

## 3. Proof for a prescribed flag

Use $x$ for the basis vector at the higher of the two input rows and $y$ for the other. A maximal triple in the lower row at slice $k$ requires

$$
                   C(y,z_k)\notin V_k+K C(x,z_k).
$$

In fact every generating cell on the right dominates the cell in question. A nonzero coefficient at the indicated output coordinate would have to occur in a dominator if the vector belonged to their span. Thus the slice either has rank-two increment or has rank-one increment with kernel $Kx$. Each slice can give at most one maximal column in that row. The lower row has at most $b=u+s$ maximal columns.

If $2r\le m$, take $x$ attaining $r$ and scan the entire high row first, with decreasing slice index, then the other row. This gives $r$ and $m-r$ distinct columns, disjoint and together exhausting all columns. In particular $b\ge m-r$. Put $C(x,Z)$ in the first $r$ coordinate positions of $Y$, as already done by this scan. The full support now has a row meeting only $r$ columns. The row bound and $\zeta_{\theta,z}\le\zeta^\theta$ prove (2), including the case of equality $2r=m$.

Suppose $2r>m$. Choose a higher row $x$ spanning a most frequent kernel, or any $x\ne0$ if $v=0$. Choose an independent lower row $y$. In one order, scan the slices from largest to smallest and within each slice scan $x$ then $y$. The lower row gets exactly $b$ pivots and the higher one $m-b$. If $2b<m$, this attains the row bound proved above.

Otherwise the higher-row count $m-b$ is at most $m/2$. Switching to the order that scans the whole higher row first gives it at least $r>m/2$ pivots. Connect the two orders by the adjacent swaps of §2. For even $m$ some order has exactly $m/2$ pivots on each row. For odd $m$ there is a swap taking the higher row from $(m-1)/2$ to $(m+1)/2$. Split the common new output half-and-half between the two maximal triples described in §2. In either case each column receives mass $1/m$ and each row mass $1/2$. This proves (2). $\square$

## 4. Choosing the flag

We can arrange that all the single increments have the same kernel. Starting with zero preceding span, repeatedly choose a slice vector $z$ for which the map from $X$ to the current quotient of $Y$ has rank two, as long as one exists. Each choice is independent of earlier slice vectors. At termination the space of maps remaining in the quotient consists entirely of maps of rank at most one.

Such a linear space of maps either has a common image line containing all images, or has a common kernel line. Indeed, write a nonzero map as $a\otimes\alpha$ with $a$ an output vector and $\alpha$ a linear form on $X$. Any other rank-one map must share its image line or its kernel line, since otherwise the sum has rank two. A map sharing only the first and a map sharing only the second would also have a rank-two sum. This proof works in characteristic two as well. The all-zero space is trivial.

In the common-image case at most one further increment is needed by surjectivity in the quotient. In the common-kernel case each remaining nonzero increment has the same kernel, also after further quotienting. Extend the chosen sequence to a basis, listing it from highest to lowest. Thus $s=v$ and $b=u+v\ge m/2$. Theorem 2 proves Theorem 1, since the full-support upper bound was attained in §3 for $2r\le m$ and is automatic when the maximal support is balanced. All bases chosen are independent of the weight. $\square$

For the rank formulation, unused coordinates can be stripped or added without changing the optimizations. This follows, for example, from restriction monotonicity of both support functionals in [ALP, §8.5 and references therein]. If a weighted factor has rank one, the problem reduces to a single matrix: an antidiagonal basis gives uniformity on the active columns, and the rank bound gives equality. With third rank at most two use [D, Thm. 9] after compression.
## 5. How a finite field changes the answer

The tensor in this section is block diagonal only in the first **two** factors. It has one shared slice space. The obstruction to equality is a common choice of flag.

### 5.1. A basic block and its bad flags

For a basis $w_1,w_2,w_3$ of $Z=K^3$ define a two-row, three-output block by

$$
     C((a,b),z)=a z_1 e_1+b z_2 e_2+(a+b)z_3 e_3,                \tag{3}
$$

where $z=\sum_i z_i w_i$. Every nonzero row uses at least two independent columns as $z$ varies, so $r=2$. If the highest slice line is one of the three coordinate lines and the highest two slices span a coordinate plane, the increments in descending order are $1,1,1$ with three different kernels. Call these six incident line-plane flags the coordinate flags of the basis. Here (2) gives the smaller value $1+2^{1-\rho}$. Conversely, if the highest line is not a coordinate line, the first increment has rank two. If it is a coordinate line but the highest plane is not coordinate, the second increment has rank two. Thus the only bad flags are the six just specified. The free-flag value is $2^\rho3^{1-\rho}$.

### 5.2. A flag covering produces a gap

Take $s_0$ blocks (3), using possibly different bases of the same $Z$. Define $X$ and $Y$ as the direct sums of the block spaces, of dimensions $n=2s_0$ and $m=3s_0$ respectively. Apply each block to its own row component and the **same** $z$, and put the outputs in their respective summands.

First the upper functional is $n^\rho m^{1-\rho}$ over the field and every extension. To see this, for any subspace $L\subset X$, filter $L$ by the first $i$ block summands of $X$. Its successive projected pieces $L_i$ in the individual blocks have dimensions summing to $\dim L$. The image span $C(L,Z)$, meaning the span of all evaluations, has dimension at least the sum of the block image dimensions of $L_i$, by projecting the analogous output filtration. On a block these dimensions are at least $3\dim L_i/2$, by (3). Thus

$$
                         \dim C(L,Z)\ge 3\dim L/2.
$$

In any bases a set of rows therefore has at least $3/2$ times as many neighboring columns in full support. Replace each row by three copies and each column by two. Hall's theorem gives a perfect matching, which projects to uniform row and column marginals. This proves the assertion for the upper value.

If every flag is bad for at least one block, we claim that

$$
 \zeta_\theta(C)\ \le\ 1+(n-1)^\rho (m-1)^{1-\rho}
             \ <\ n^\rho m^{1-\rho} \qquad(0<\rho<1).               \tag{4}
$$

Fix any bases and choose a block that is bad for the resulting flag. Make its two-dimensional input space a coordinate subspace by triangular input changes, which preserve all maximal triples [D, Lemma 3]. Explicitly put two independent vectors of this subspace in echelon form with different leading indices, taking the smallest index as leading. Replace the basis vectors at those indices by these vectors. Each replacement involves only its own nonzero pivot and larger indices. An original maximal position retains a nonzero coefficient, and every new position lies below an original one. Thus maximal support is unchanged.

Consider the lower of those two row indices. The necessary condition in §3 applies using only dominators from this block, even with the full output basis unchanged and even if other rows intervene. The three unit increments have distinct kernels. Hence this row has at most **one** maximal column. Group the columns into that one allowed column and the other $m-1$ columns, choosing any column if there is no such entry. If the row mass is $q$, the other rows have entropy contribution bounded via $h(q)+(1-q)\log(n-1)$. For $q\ge1/m$, the column entropy is at most $h(q)+(1-q)\log(m-1)$. Maximizing their weighted average gives the first bound in (4). For $q<1/m$ use column entropy at most $\log m$ and monotonicity of the row entropy bound up to $1/n>1/m$. The boundary value $q=1/m$ was already covered. Strictness in (4) follows from strict weighted Holder on $(1,n-1)$ and $(1,m-1)$, since $n\ne m$.

Conversely, if a flag is bad for no block, choose a balanced maximal support for every block with this common flag by Theorem 2. Concatenate block input bases in one order and output bases in reverse block order. No other block can dominate a selected maximal triple. Giving the blocks equal masses proves equality with the upper value. In particular this works over any extension admitting a line outside all the listed coordinate lines.

### 5.3. An explicit binary example

Over $\mathbb F_2$ identify each nonzero vector with its integer code $x_0+2x_1+4x_2$ in the standard coordinate system. Use the five block bases

$$
 (1,2,4),\quad (1,2,5),\quad (1,3,6),\quad (3,5,7),\quad (4,6,7).
$$

They are bases because no listed third point equals the binary sum of the first two. A flag is a point in a plane, the latter specified by the nonzero vectors $x,y,x+y$. The five triples cover all $21$ flags. For a short verification, the following rows list, for each point, the pairs of other points in the three planes through it. In each pair at least one entry occurs with that row's point in one of the five triples.

$$
 \begin{array}{c|ccc}
  1&23&45&67\\
  2&13&46&57\\
  3&12&47&56\\
  4&15&26&37\\
  5&14&27&36\\
  6&17&24&35\\
  7&16&25&34
 \end{array}
$$

Consequently the $10\times15\times3$ tensor satisfies (4). On any proper extension choose a highest line generated by $(1,\alpha,0)$ with $\alpha\notin\mathbb F_2$. It is not one of the listed lines and gives equality with the upper value. At $\rho=1/2$, for example, the ground-field value is at most $1+\sqrt{126}<\sqrt{150}$, and the extension value is exactly $\sqrt{150}$. Five is minimal for this particular covering scheme: each point needs all three planes, a basis through it covers only two, and four triples give only twelve point incidences instead of the required fourteen. No minimality for general tensors is asserted.

### 5.4. No bound on extension degree at fixed third dimension

**Theorem 3.** Fix a finite field $K=\mathbb F_q$ and a positive integer $M$. There exists a tensor defined over $K$ with third dimension three and first two dimensions in ratio $2:3$ for which on every edge weight $(\rho,1-\rho,0)$ with $0<\rho<1$ the upper value is unchanged under extension, and the lower value is strictly below it over **every** extension of degree at most $M$. A finite extension does attain the upper value.

*Proof.* Set $d=\operatorname{lcm}(1,\ldots,M)$ and $F=\mathbb F_{q^d}$. Over $F$ take the construction of §5.2 with a block for each ordered basis of $F^3$. This redundant list covers every flag. To define a tensor over $K$, retain just three slices. In each slice, replace every $F$-entry by the $d$-by-$d$ matrix of multiplication by that entry in a single chosen $K$-basis of $F$. Thus only the row and column dimensions are multiplied by $d$.

On extending scalars to $F$, these matrices diagonalize simultaneously. Indeed multiplication by a generator of $F$ over $K$ has separable minimal polynomial of degree $d$, with $d$ different roots in $F$. Every multiplication matrix is a polynomial in this one. In the common basis the diagonal entries are the field embeddings, one of them the identity. Permuting rows and columns accordingly gives the blocks of §5.2 and their field conjugates, all sharing the same slice space. Thus the upper value over $F$ is the full dimensional bound and the lower value satisfies the strict inequality (4), with the enlarged dimensions. Every field of degree at most $M$ embeds in $F$ over $K$. The lower optimization can only increase as more bases become available, while the upper optimization can only decrease. This proves the required strict gaps over the smaller fields. Over a proper finite extension of $F$, take a highest line not defined over $F$. All blocks are then good, giving equality. The upper bound is also full over any extension, since one may embed both fields over $K$ into a common overfield and use the split expansion argument there. $\square$

### 5.5. Exhaustive finite check

For a fixed three-slice order over the field of two elements, check/flags.py enumerates maps onto dimensions one through four modulo output basis changes. In scan order, each first independent column is set to the next coordinate vector. A dependent column is allowed to be any vector in the preceding span. This normal form gives respectively $63,651,1395,651$ maps before discarding those with an inactive row direction. Of the $2715$ left, the fixed flag gives the free value in $2667$ cases and a strict loss at interior weights in $48$. In each case the program recomputes maximal triples by all row bases and all output flags, independently of the increment formula. It checks the coverage of all output columns and the maximal possible smaller row degree, capped at $\lceil m/2\rceil$. It also checks all $168$ ordered bases of the common three-space against each basic block of the five-block example. The proofs in §§2–5 do not depend on the enumeration.


## 6. Sources and distinctions

- [ALP] Josh Alman, Baitian Li and Kevin Pratt, [The edge of the asymptotic spectrum of tensors](https://arxiv.org/pdf/2604.01386#page=57), §8.5, Conjecture 8.14 and Proposition 8.15. The regularized equality is an existing result.
- [D] Zibo Diao, [A Single-Copy Gap for Tensor Support Functionals on the Boundary](https://hexagonmath.org/2612.09072v1), especially Theorems 1, 2, 5 and 9, Lemma 3 and the larger-cell-first scan in the proof of Theorem 5. The general counterexample, the filtration criterion and the unweighted two-slice case belong to this paper.
- [CVZ] Matthias Christandl, Péter Vrana and Jeroen Zuiddam, [Universal Points in the Asymptotic Spectrum of Tensors](https://arxiv.org/pdf/1709.07851), §2 for support functionals.

The proposed results here are the exact fixed-flag computation in two weighted rows, the adjacent-swap argument, the sharp minimum-rank consequence and the finite-field constructions. The lower functional studied here is not in general an ordinary spectral point. These field effects on the single-copy optimization do not give a separation between the two rational orders in Eto's Question 4.13.
