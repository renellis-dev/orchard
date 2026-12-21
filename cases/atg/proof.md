# Exact extraction of two independent pairs from a four-party tensor

[Arithmetic tensor geometry](README.md) · [中文主证明](proof.zh-CN.md) · [Verification](#10-verification-and-scope)

**Orchard research draft · 21 December 2026 · awaiting independent review**

We determine the rate in [Eto, §7.6 and Proposition C.11](https://hexagonmath.org/pdf/2612.04265v1#page=36) for every nonzero rational parameter, extend the statement to sparse rectangular coefficient matrices, and resolve the [three-copy question following Corollary C.6](https://hexagonmath.org/pdf/2612.04265v1#page=58). We also give a counterexample to retaining the exact diagonal count of Remark C.16 under summand-dependent permutations. All maps are rational and all restrictions are exact unless a congruence is expressly specified.

## 1. Statement

The sites, in order, are $a,a',b,b'$. Let $C=(c_{ij})$ be a nonzero $u$-by-$v$ rational matrix. Write $s$ for the number of its nonzero entries. Define

$$
T(C)=\sum_{i,j}c_{ij}|i,i,j,j\rangle,\qquad
X_{M,N}=\sum_{i=0}^{M-1}\sum_{j=0}^{N-1}|i,i,j,j\rangle .
$$

An expression $Y\le Z$ means that one linear map at each site takes $Z$ to $Y$. Products group all factors at each site. $D_A(k)$ is a $k$-valued common basis label on the sites of $A$ with unit factors elsewhere. Denote the full four-site diagonal by $\langle k\rangle$, so $\langle J\rangle\otimes Z$ is the direct sum of $J$ copies of $Z$. Define

$$
P_n(C)=\max\{MN:X_{M,N}\le T(C)^{\otimes n}\},\qquad
r(C)=\lim_{\eta\downarrow0}\sup_{\substack{n,M,N,J\ge1,\ J\le2^{\eta n}\\
X_{M,N}\le\langle J\rangle\otimes T(C)^{\otimes n}}}\frac{\log_2(MN)}{n}.
$$

All dimensions and powers are integers. The model makes no assertion about the success probability of a physical operation.

**Theorem 1.** For every such matrix,

$$
\lim_{n\to\infty}\frac{\log_2 P_n(C)}{n}=r(C)=\log_2 s.
$$

For $C_\kappa=\left(\begin{smallmatrix}\kappa&1\\1&1\end{smallmatrix}\right)$, put $T_\kappa=T(C_\kappa)$. Thus the rate is $2$ for $\kappa\ne0$ and $\log_2 3$ for $\kappa=0$. The latter concerns the extraction rate only. It does not evaluate the square functional at $T_0$.

**Theorem 2.** $P_3(C_{-1})=16$. In particular $X_{4,5}\nleq T_{-1}^{\otimes3}$, even though $X_{4,4}\le T_{-1}^{\otimes3}$. By [Eto, Lemma 7.4](https://hexagonmath.org/pdf/2612.04265v1#page=32) the statement also applies to the four-qubit linear cluster state in the indicated site order.

## 2. The short spectral argument

Flatten the source across $ab\mid a'b'$. Its rank is $s$. Hence $MN\le Js^n$ for every admissible restriction, proving the upper bounds.

Suppose all entries are nonzero. For each spectral point $\varphi$ on four-site rational tensors let $H=\log_2\varphi$ and $\delta(A)=H(D_A(2))$. Each such functional yields a spectral space on the metric quotient, by [OpenAI, Arithmetic tensor geometry, §3.2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=8). Merging zero-distance sites retains their local registers. Equivalently one can use the copying inequality on the original legs. In particular $H(D_A(q))=\delta(A)\log_2 q$.

The row index is readable on $A=\{a,a'\}$. Each row block of $T(C)$ is mutually restrictable with $D_{\{b,b'\}}(v)$ by inverting the nonzero diagonal coefficients at one site. Applying [OpenAI, Corollary 4.1, equation (4.2)](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=9) to the uniform row distribution gives

$$
H(T(C))\ge\delta(A)\log_2 u+\delta(\{b,b'\})\log_2 v=H(X_{u,v}).
$$

This holds for **every** spectral point on the four sites. For any $\ell\ge1$ the comparison between $X_{u,v}^{\otimes\ell}$ and $\langle2\rangle\otimes T(C)^{\otimes\ell}$ is therefore strict at all spectral points. By [OpenAI, Proposition 3.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=8) there exists a constant $K_\ell$ independent of $m$ such that

$$
X_{u,v}^{\otimes\ell m}\le\langle K_\ell 2^m\rangle\otimes T(C)^{\otimes\ell m}.
$$

The direct-sum overhead per input tends to $1/\ell$ bits as $m$ increases. The fewer than $\ell$ leftover factors can be handled at a cost of at most $(uv)^\ell$ summands by selecting a nonzero input coordinate separately for each output basis term. Taking $\ell$ arbitrarily large proves $X_{u,v}\lesssim T(C)$ in the asymptotic restriction order and gives $r(C)=\log_2(uv)$.

The comparison uses the readable-label result of ATG. The two-error theorem about a supremum over planar functionals alone would not imply the required inequality for every four-site spectral point.

## 3. An explicit construction without spectral duality

Here is a second proof that includes sparse matrices and removes the external direct sum. It adapts the integer constraint and square in [OpenAI, §7.1, pp. 24–25](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=24).

**One block.** Write $R(q)=D_{\{a,a',b\}}(q)$. Temporarily let $C$ have $q$ rows, each containing at least $d\ge1$ nonzero entries. There are four local maps depending on $z\in\mathbb Q^\times$ that send $R(2q-1)\otimes T(C)$ to a polynomial in $z$ of degree at most $(q-1)^2$ with constant term $R(q)\otimes X_{q,d}$.

To see this, let $B'e_y=(1,y+1,\ldots,(y+1)^{d-1})^t$ for every column $y$, with zero-based indices. For row $g$, choose $d$ support positions. The matrix whose rows are $c_{gy}(B'e_y)^t$ at these positions in the chosen order is invertible by Vandermonde. Place its inverse in the corresponding columns of $B_g$, with other columns zero. Thus $\sum_y c_{gy}(B_g e_y)(B'e_y)^t=I_d$.

Let $L_t(U)$ be the Lagrange cardinal polynomials for $t=1,\ldots,2q-1$. For local input labels $x,y,t$, apply

$$
\begin{aligned}
 a&:\ e_{x,t}\mapsto\sum_v t^v z^{2xv}e_{x,v},\\
 a'&:\ e_{x,t}\mapsto\sum_w ([U^{x+w}]L_t(U))z^{-x^2-2xw}e_{x,w},\\
 b&:\ e_{y,t}\mapsto\sum_g t^g z^{g^2}e_g\otimes B_ge_y,\\
 b'&:\ e_y\mapsto B'e_y .
\end{aligned}
$$

Here $x,g,v,w\in\{0,\ldots,q-1\}$. Interpolating $U^{v+g}$ and taking its coefficient of $U^{x+w}$ gives $\sum_t t^{v+g}[U^{x+w}]L_t(U)=[v+g=x+w]$. On the surviving terms the exponent is $2xv-x^2-2xw+g^2=(g-x)^2$. Thus the joint tensor is polynomial even though individual maps can have negative powers. Its constant term has $x=g$ and $v=w$, and the two matrix maps then produce the independent identity $I_d$. This proves the claim.

**Batching and reuse.** Run $p$ blocks in parallel with the same variable. The product is polynomial of degree at most $p(q-1)^2$. Extract the constant coefficient using $L=1+p(q-1)^2$ distinct nonzero rational evaluation points. The three sites use $R(L)$ to choose the point. Apply the scalar interpolation weight at $a$. Site $b'$ needs no evaluation register. This gives an exact restriction

$$
R(q^p)\otimes X_{q^p,d^p}
\le R((2q-1)^pL)\otimes T(C)^{\otimes p}.
$$

Only after interpolation is the returned register an independent three-site diagonal. With a fresh $R(2^p)$ it supplies the next $R((2q-1)^p)$ by truncation. Provide $R(L)$ afresh each round. Perform $m$ such rounds and discard the last shared register by selecting its zero coordinate at each of its three sites. We obtain

$$
X_{q^{pm},d^{pm}}\le R(K)\otimes T(C)^{\otimes pm},\qquad
K=(2q-1)^p 2^{p(m-1)} L^m.
$$

It would be unsafe to feed individual evaluations into the next round before extracting the coefficient. Off-diagonal labels need not agree, and a later negative power can create an incorrect constant term. The included composition test reproduces a counterexample to that shortcut.

**Arbitrary support.** Return to the original matrix $C$. Group the rows of its Kronecker power of order $h$ by the counts of their $u$ row letters. There are at most $(h+1)^u$ types. Row support size is the product of the individual support sizes and is constant on a type. Retain a type with the most nonzero entries in total, restricting both row legs accordingly. For its $q$ rows of common degree $d$ we have $qd\ge s^h/(h+1)^u$ and $q\le u^h$. In the full-support case retain all rows. Apply the preceding construction to this matrix with $p=m=h$. It uses $h^3$ original inputs and $\log_2 K=O_C(h^2)$ auxiliary bits. The logarithm of the product of output dimensions is at least

$$
h^3\log_2 s-u h^2\log_2(h+1).
$$

If $\operatorname{rank}C\ge2$, a single original input yields $R(2)$. Restrict to an invertible two-by-two minor, contract $b'$ by the all-ones functional and map the two independent row vectors at $b$ to the two standard basis vectors. Consequently $\lceil\log_2 K\rceil$ extra original inputs supply $R(K)$. For rank one, the support is a Cartesian product and local scalings give the full output on it in one step. Given any large $n$, choose the largest $h$ with $h^3+A h^2\le n$ for a sufficiently large fixed $A$. Contract spare inputs to the scalar $1$. Then $h^3/n\to1$ and the upper bound proves Theorem 1. For the dense binary family the construction gives equal output dimensions $2^{n-O(n^{2/3})}$ without external assistance.

## 4. Three copies of the signed tensor

After complementing each input bit the coefficient matrix is $H=(\chi_y(x))_{x,y\in\mathbb F_2^3}$, where $\chi_y(x)=(-1)^{x\cdot y}$. Then $HH^t=8I$. Write words as integers from $0$ to $7$.

**Lower bound.** Use the following row and column groups. Both legs on each side output the group number. One leg on each side also applies the indicated weight. The [machine-readable table](witness.json) gives pairs of word and weight in this order.

| Group | Rows | Row weights | Columns | Column weights |
|---|---|---|---|---|
| 0 | 0 | 1 | 0 | 1 |
| 1 | 5 | 1 | 7 | 1 |
| 2 | 1,3,7 | −1,1,1 | 1,2,3 | −1,1,1 |
| 3 | 2,4,6 | −1,1,1 | 4,5,6 | −1,1,1 |

With $P,Q$ the two weighted grouping matrices, $PHQ^t$ is the all-ones four-by-four matrix. Within either output pair unequal indices have zero coefficient. This realizes $X_{4,4}$.

**Rigidity at equality.** For arbitrary local maps taking the source to $X_{M,N}$, form rank-at-most-one matrices $U_x$ from the two images of the row basis vector and $V_y$ from the two images of the column basis vector by outer product. Let $U,V$ have the corresponding vectorizations as columns. Then

$$
UHV^t=\operatorname{vec}(I_M)\operatorname{vec}(I_N)^t.
$$

Thus $\operatorname{rank}U\ge M$ since the column space contains $I_M$ after reshaping and has a basis of rank-one matrices. Likewise $\operatorname{rank}V\ge N$. Since $H$ is invertible, Sylvester's inequality gives $M+N\le9$ as in [Eto, Proposition C.3](https://hexagonmath.org/pdf/2612.04265v1#page=57).

At equality both inequalities on the dimensions of the column spaces are equalities. Express $I_M$ in a rank-one basis of $M$ members. All coefficients are nonzero by rank. Absorb them into the left factors to write $I_M=AB^t$ with square invertible $A,B$. The transformation $Z\mapsto A^{-1}ZB^{-t}$ fixes $I_M$ and sends the scaled basis matrices to the diagonal matrix units. Every nonzero $U_x$ is therefore carried to a single nonzero diagonal entry. The same holds for $V_y$. Thus arbitrary restrictions attaining equality reduce to weighted disjoint nonempty groups on each side, with possible deleted indices. All surviving weights are nonzero. Every block sum equals one.

For $MN>16$ the only remaining possibilities up to symmetry are $(4,5)$ and $(3,6)$, both at equality.

**Excluding $(4,5)$.** At least two of the five column groups are singletons. Translate indices to put two of them at $0,w$, absorbing the resulting row signs in the row weights. Normalize the weight of column $0$ to one by reciprocal global scalings. In each row group the sum of weights is one and their signed sum against $\chi_w$ equals the same nonzero $r$.

If $r=\pm1$, each row group has weight sum one on the half $\chi_w=r$ and zero on the opposite half. Each uses exactly one point of the first half. A group using the other half needs at least two points there. Thus at least two row groups are singletons $x,x'$, both with weight one. Each column group needs some $y$ for which $\chi_y(x)=\chi_y(x')$, since otherwise the two outputs are opposite. There are only four such columns for five disjoint groups.

If $r\ne\pm1$, each row group must use both halves and hence exactly one point in each, with weights $(1+r)/2$ and $(1-r)/2$ respectively. Each character other than $0,w$ sums to zero on each half. For any of the other three column groups the four output row values therefore sum to zero instead of four.

**Excluding $(3,6)$.** There are at least four singleton columns. Translate and normalize as above, calling four of them $0,u,v,w$. The three disjoint row groups yield the same affine combination of the sign triples $(\chi_u,\chi_v,\chi_w)$, with all three coordinates nonzero.

If $u,v,w$ are dependent, the four frequencies form a plane. Their four character sums determine the total weight on each of the four cosets of its annihilator by an invertible four-by-four Walsh transform. Some coset has nonzero total in all three groups, impossible for a coset of size two.

Otherwise the eight triples are the eight vertices of the sign cube. No three vertices are collinear. A triple containing an edge spans a plane of the form $x_i=\pm1$ or $x_i=\pm x_j$ with four vertices. Changing the sign of the right-hand side gives a plane containing exactly the other four vertices. An edgeless triple consists of vertices of one parity, since two vertices of opposite parity are adjacent or antipodal and a vertex has only one antipode. In zero-one coordinates, these three are at Hamming distance two from the omitted vertex of that parity. The affine extension of this distance has level set two through just those three cube vertices.

* If one group is a singleton, each other group has size at least three, so one has size three. Its plane contains the singleton as a fourth vertex. Every vertex available for the last group belongs to the plane with the sign reversed. The singleton does not satisfy that reversed equation and therefore cannot lie in the affine span of the last group.
* If two groups have size two, intersection of their lines requires four coplanar vertices. They form a rectangle. Disjoint pairs with intersecting lines are its diagonals, whose common midpoint has a zero coordinate in sign coordinates.
* The only other sizes are $2,3,3$. A four-vertex plane meeting the line of the pair can meet it only at an endpoint or at the midpoint, or contain the line, by the two plane equations above. Endpoints would require a zero weight, the midpoint has a zero coordinate, and containment requires five coplanar vertices. Hence both triples are edgeless, one of each parity. The pair consists of their two respective omitted vertices $A,B$. In zero-one coordinates the affine extensions of the distances to $A,B$ sum to the constant $d(A,B)\le3$ on their line. Membership in both triple planes would require their sum to be four.

This proves Theorem 2.

## 5. The precise diagonal count under separate permutations

[Remark C.16](https://hexagonmath.org/pdf/2612.04265v1#page=62) gives the diagonal, high-error-only count $\sum_{j<cn/\nu_2(\kappa-1)}\binom{n}{j}$ for odd integral $\kappa\ne1$. Interpret relabelling as allowing separate scaled basis permutations in each direct summand. After complementing bits put $A_{xy}=\kappa^{\operatorname{wt}(x\land y)}$ for two-bit words, with bitwise AND. A summand has entries $u_xv_y A_{\pi(x),\rho(y)}$. The permutations are listed from output index to input index, with $e=0123$. Use the same permutation at the two sites in a pair and implement each scale at one site of the pair.

For $\kappa=-1$, the following three matrices sum exactly to the all-ones matrix.

| $\pi$ | $\rho$ | $u$ | $v$ |
|---|---|---|---|
| $e$ | $e$ | $(1,1/2,1,1)$ | $(1,-1,2,1)$ |
| $0312$ | $e$ | $(-1,-1/2,1,-1)$ | $(1,-1,2,-1)$ |
| $0231$ | $e$ | $(1,1,-1,1)$ | $(1,1,1,-1)$ |

All scales are nonzero and dyadic. Tensoring $m$ times yields $3^m$ terms with height $O(n)$ and zero errors for $n=2m$. The diagonal count at $c=2$ is $4^m$.

For $\kappa=k\in\mathbb Q\setminus\{0,1,-1\}$ put $D=k^2-2k-1,\ t=-(k+1)/(k-1)$. Allowing zero scales, the next three matrices also sum to the all-ones matrix.

| $\pi$ | $\rho$ | $u$ | $v$ |
|---|---|---|---|
| $e$ | $2103$ | $((k^2-1)/D,(1-k)/(k+1),0,0)$ | $(1,1,t,t)$ |
| $0213$ | $3102$ | $(-2k/D,1/(k+1),(1-k)/(k^2+k),0)$ | $(1,1,-k,-k)$ |
| $0231$ | $3201$ | $(0,1/(k+1),2/(k^2+k),1/k)$ | $(1,k,k,1)$ |

Both identities follow by substitution. In the second one multiplication by $k(k-1)(k+1)D$ reduces each coordinate to a polynomial identity of degree at most eight, so nine distinct regular test values also suffice. For a fixed odd integer $k\ne\pm1$, multiply every local matrix by a common fixed odd integer that clears the odd parts of all denominators. After tensoring the resulting odd multiplier $B$ has $O(n)$ bits. Multiply one site's map by an integer representative in $[0,2^{cn})$ of the inverse of $B$ modulo $2^{cn}$. This realizes the comparison with zero low error and height $O(n)$. Take $c>\nu_2(k-1)$.

The construction refutes retention of the *exact* count under this interpretation. The number of terms remains exponential. This does not establish subexponential growth for scaled permutations or address the case of a single common relabelling across terms.

## 6. Optimal two-input count in the signed case

With $\kappa=-1,n=2$, allow each summand independent dyadic scaled permutations, possibly including deletions. Require the residual to have entries in $2^\ell\mathbb Z$ with no small real error. The minimum is one at $\ell=1$, two at $\ell=2$, and three for every $\ell\ge3$ and for exact equality.

Write $H=A$ for the four-by-four Walsh matrix. One term works modulo two. One cannot work modulo four, since a full-support scaled permutation of $H$ has a two-by-two submatrix with cross-ratio $-1$, whereas both cross-products would be $1$ modulo four. In the notation of §5, write $F(\pi,\rho;u,v)$ for the corresponding matrix. The following sum is one entrywise modulo four:

$$
F(0132,e;(5,7,10,14)/8,(1,-2,-1,2))
+F(e,e;(3,1,-2,-6)/8,(1,6,15,10)).
$$

It remains to rule out two terms modulo eight. Look only at the target support. Different permutations within a pair just give zero scales at indices where their preimages differ. Normalize the permutations in the first term by permuting the output rows and columns, then multiply entrywise by $H$. Every permutation of $\mathbb F_2^2$ is affine, since the affine group has $4\cdot6=24$ elements. The translational signs factor into row and column scalings. We obtain

$$
H+8E=uv^t+\operatorname{diag}(a)H_D\operatorname{diag}(b),\qquad
(H_D)_{xy}=(-1)^{(Dx)\cdot y},
$$

where $E$ is integral and $I+D$ is invertible over $\mathbb F_2$, being the linear map for the second pairing before the entrywise multiplication. Right multiplication by $H/4$ makes the left side $I+2EH$, of odd determinant. A singular $D$ gives rank at most two for $H_D$, hence at most three in total. Thus $D$ is invertible. Reindex rows by $i=Dx$. The exceptional column is $Pi$, where $P=D^{-1}$ cycles the three nonzero words. Both $P$ and $I+P$ are invertible.

The transformed column vector in the second term is evaluated at $i+j$ because the sum over $y$ has signs $(-1)^{(i+j)\cdot y}$. Rescale each of the two nonzero column profiles by a power of two, compensating in the row profile, so its entries are integers with at least one odd. Divide each row by the largest common power of two of its two row coefficients (allow a negative exponent). With new letters the equations read

$$
a_i b_{i+j}-c_i d_j = t_i([j=Pi]+2E'_{ij}).
$$

All four profiles and $E'$ are integral, each row has at least one of $a_i,c_i$ odd, and the diagonal equation shows that the positive power-of-two factor $t_i$ is an integer, possibly one.

Reduce off the exceptional positions modulo two. If only $a_i$ is odd, the odd support of $b$ must be the singleton $\{i+Pi\}$, so this occurs at most once. If only $c_i$ is odd, the odd support of $d$ must be $\{Pi\}$, again at most once. If both exceptional types occur, the two remaining rows require two singleton sets to agree after two different translations, impossible since distinct singletons differ in two positions. If just one type occurs, the other three rows force the other support to contain three different elements, while any such row permits at most two. Thus all row coefficients are odd. Each fixed $j$ then forces three entries of $b$ to have the parity of $d_j$. These triples overlap and cover the four words. Hence all entries are odd.

Recenter indices at a row of least $t_i$, translating columns by the corresponding exceptional column and the profile $b$ by the sum of the shifts. Label the three nonzero words so $P$ sends $1,2,3$ to $2,3,1$. Modulo $2t_0$ we now have $b_{i+j}=f_i g_j$ for $j\ne Pi$ with units $f_i=c_i/a_i$, $g_j=d_j$. Normalize $f_0=1$ by moving the former $f_0$ into $g$. For $i\ne0$, row zero, column zero and position $(i,i)$ give $g_i=b_i,\ f_i=b_i/g_0,\ b_i^2=b_0g_0$. Position $(1,3)$ gives $b_1b_3=g_0 b_2$. Squaring and cancelling units gives $b_0=g_0$. This contradicts the nonzero residue at $(0,0)$, an odd multiple of $t_0$ before division by an odd unit.

## 7. Arithmetic comparison in this family

Use integral representatives, $X=X_{u,v}$ and $T=T(C)$. For the modular preorder of [ATG §5.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=12) and blocked preorder over $\mathbb Q$ of [OpenAI, Adelic comparison for tensors and Hodge filtrations, Definition A.2](https://github.com/openai/math/blob/main/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=8),

$$
X\preceq_B T\iff X\preceq_M T\iff s=uv,\qquad
T\preceq_B X\iff T\preceq_M X\iff \operatorname{rank}C=1.
$$

Blocked comparison implies modular comparison by the companion paper's Lemma A.3. Modular comparison respects flattening ranks by ATG Lemma 5.2. Use $ab\mid a'b'$ for the forward direction and $aa'\mid bb'$ for the reverse. These give the two necessary conditions. For sufficiency, the first follows from the asymptotic restriction proved above and the second from an exact scaling. We spell out the bounded-block step, in the spirit of [Eto, Proposition 4.6](https://hexagonmath.org/pdf/2612.04265v1#page=18).

Let the target and source be integral $Y,Z$. Given $\epsilon>0$, precision $c\ge1$ and seed bound $b\ge1$, choose $l$ so for every $j\ge l$ the exact rational restriction uses at most $2^{\epsilon j/2}$ copies of $Z^{\otimes j}$. Greedily combine whole seeds until their total size reaches $l$, then start again. Blocks have sizes in $[l,l+b-1]$ except for a final bounded remainder. Treat it by a bounded sum of single-coordinate restrictions. For large $n$ expansion uses at most $2^{\epsilon n}$ terms, also at most $e^{\epsilon n}$. Use fixed decompositions for this finite list of sizes. Multiply each local map by a common positive integer $D$ to clear denominators. For $t$ blocks the common multiplier is $D^{4t}=2^a B$ with $B$ odd. Choose $0\le r<2^{cn}$ with $rB\equiv1\bmod 2^{cn}$ and supply $2^{-a}r$ as the scalar on each term. The result is $rB Y^{\otimes n}$. The low error vanishes, the high error has the required divisibility and the scalar height is $O(n)$. No equality of these preorders beyond this family is asserted.

## 8. Simultaneous rates and the price of assistance

The next theorem characterizes each output rate separately and permits overlaps away from one private site per label. It gives a class of tests for which the answer to [Eto, Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=18) is affirmative.

Take $m$ sets of sites $A_i$, each of size at least two. For each $i$ fix a site $l_i$ of $A_i$ in no other set. Write $I=\bigcup_i A_i$. For a finite nonempty set $\Omega$ of tuples and $c_x\in\mathbb Q^\times$ let
$$
T=\sum_{x\in\Omega}c_x\bigotimes_{i=1}^m\bigotimes_{v\in A_i} e_{x_i}^{(v,i)},
\qquad Y(\mathbf M)=\bigotimes_{i=1}^m D_{A_i}(M_i).
$$
Group the factors of each site. In particular, $l_i$ has no other input register besides its own label and any externally supplied copy index. For $p$ on $\Omega$, $X_S$ denotes the random tuple projected onto coordinates in $S$ and $h_p$ denotes base-two Shannon entropy.

**Theorem 3.** Given $R_i,\gamma\ge0$, for all large $n$ one can achieve
$$
Y(\mathbf M)\le \langle J\rangle\otimes T^{\otimes n},\qquad
\log_2 M_i\ge nR_i-o(n),\qquad \log_2 J\le n\gamma+o(n)
$$
if and only if there is a **single** distribution $p$ on $\Omega$ such that
$$
\sum_{i\in S}R_i\le h_p(X_S)+\gamma
\qquad(\varnothing\ne S\subseteq[m]).
\tag{1}
$$
For the rate statement with $\gamma=0$, one may require $J=1$. If instead the dimensions are fixed as $M_i=d_i^n$, $R_i=\log_2 d_i$, the minimum copy exponent is still the smallest $\gamma$ in (1). This last assertion allows subexponential overhead at exponent zero. The optimum for these fixed dimensions also holds for the modular and blocked comparisons defined below.

**Necessity, including a finite rank deficit.** Flatten with exactly the $l_i$ on the row side. Set $D=\prod_i M_i$ and $M_S=\prod_{i\in S}M_i$. The target contains an identity submatrix of order $D$, since each label is also present on the other side. If a mapped source has flattening rank $r>0$, the column space is contained in the span of vectors
$$
\bigotimes_i u_i(j,x_i^n),\qquad j\in[J],\quad x^n\in\Omega^n,
$$
where $u_i$ is the image of the corresponding basis vector at $l_i$. Select $r$ linearly independent vectors from this spanning family and choose one of them uniformly. For any fixed $j,x_S^n$ at most $D/M_S$ chosen vectors can have these indices, by the dimension of the remaining space. Every atom of $(j,X_S^n)$ thus has probability at most $D/(rM_S)$. Take $p$ to be the average over time of the one-coordinate distributions of the chosen word. Entropy subadditivity and concavity give, simultaneously for all $S$,
$$
\log_2 M_S-\log_2(D/r)\ \le\ h(j,X_S^n)
\ \le\ \log_2 J+\sum_{t=1}^n h(X_{S,t})
\ \le\ \log_2 J+n h_p(X_S).
\tag{2}
$$
In an exact restriction $r=D$. Divide by $n$ and take a convergent subsequence of distributions.

**Sufficiency.** For a spectral point, reorder the coordinates so that $1\ge w_1\ge\cdots\ge w_m\ge w_{m+1}=0$, where $w_i=\delta(A_i)$ for $i\le m$. The upper bound on $w_i$ holds by restricting a full diagonal. In every conditional block apply [ATG, Corollary 4.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=9) to the next readable coordinate using its conditional distribution. The leaf blocks are nonzero pure tensors. With $[i]=\{1,\ldots,i\}$, this gives
$$
H(T)\ge\sum_i w_i h_p(X_i\mid X_{[i-1]})
=\sum_i(w_i-w_{i+1})h_p(X_{[i]})
\ge\sum_i w_i R_i-\gamma.
$$
Only the order of reading depends on the spectral point. For a length $\ell$ block take $M_i=2^{\lfloor\ell R_i\rfloor}$ and a supply of $2^{\lceil\ell\gamma\rceil+1}$ direct copies of $T^{\otimes\ell}$. The comparison is now strict at every spectral point. Proposition 3.1 of ATG gives a constant factor $K_\ell$ for any number of repetitions. Contract the remaining $<\ell$ inputs to a scalar. For each $\ell$, choose strictly increasing thresholds so that for all $n$ beyond the threshold, $(\log_2 K_\ell+\ell)/n\le1/\ell$. Increasing $\ell$ stepwise at those thresholds gives the rates. For fixed target powers use $d_i^\ell$ exactly and handle the remainder by at most $\prod_i d_i^\ell$ extra copies as a multiplicative factor. In particular the limit of the normalized logarithm of the least number of direct copies in this case is
$$
\min_{p\ \mathrm{on}\ \Omega}\max\left(0,\max_{\varnothing\ne S\subseteq[m]}
\left[\sum_{i\in S}R_i-h_p(X_S)\right]\right).
$$

**Eliminating assistance at rate zero.** Encode $T$ by its multilinear polynomial with a variable for each basis index at each site. Factor it into irreducibles over $\mathbb Q$. In each group of variables belonging to one site, the highest degrees and lowest degrees of nonzero polynomials add separately under multiplication. Each factor is therefore multilinear on a disjoint set of sites, and the support is a Cartesian product across factors. A nonconstant label has all readers in one factor since otherwise mixing two terms from different factors would allow a disagreement. Constant labels have zero rate when $\gamma=0$ and may be dropped. Project $p$ onto the labels in each factor and apply sufficiency to them separately.

For an irreducible factor $g$ involving at least two sites, pick any two sites and variables $u,v$ at them with nonzero partial derivatives. The polynomial $g g_{uv}-g_u g_v$ cannot vanish identically since the prime $g$ cannot divide either nonzero derivative of smaller total degree. Choose rational values making it nonzero. Contract just the remaining sites to these values. The resulting bilinear form has rank at least two, since any rank-one or zero form satisfies the vanishing identity. Thus each edge of a spanning tree on the sites can receive a binary EPR pair using one input. Project onto equal incident labels at each vertex to get a common binary label on that component. Consequently $o(n)$ extra copies supply the required $2^{o(n)}$-valued diagonal there. For total budget $N$, choose the largest $n$ whose cost including this overhead is at most $N$. For every fixed $\epsilon\in(0,1)$, $\lfloor (1-\epsilon)N\rfloor$ fits eventually, so $n/N\to1$. The component protocols can act independently.

**Arithmetic comparison.** Use integral representatives. Extend the two tests in §7 to a budget of $2^{(\gamma+\epsilon)n}$ terms for every $\epsilon>0$, with all other quantifiers unchanged. For the blocked test count the terms in its expansion. At $\gamma=0$ this is the original convention after rescaling $\epsilon$. The argument in §7, with block exponent $\gamma+\epsilon/2$ and the number of sites in place of four, converts the fixed-target exact upper bound to the blocked test. The blocked test implies the modular one by expanding blocks in the local maps.

Conversely fix $c>1+\sum_i R_i$ integral. On the identity submatrix of order $D=(\prod_i d_i)^n$ the approximating restriction has a submatrix $P$ within $2^{-cn}$ entrywise of $B=I_D+2^{cn}Z$, $Z$ integral. Following the determinant argument of [ATG, Lemma 5.2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=13), $|\det B|\ge1$ by oddness. If $\operatorname{rank}P=r_0$, all but at most $r_0$ singular values of $B$ are at most $D2^{-cn}\le2^{-n}$ by restricting to the kernel of $P$. All singular values are at most $2^{Kn}$ for a constant $K\ge0$ by the height bound, fixed inputs and exponential number of terms. Thus
$$
1\le|\det B|\le 2^{Kn r_0-n(D-r_0)},\qquad r_0\ge D/(K+1).
$$
Use (2) with the rank $r\ge r_0$ of the whole flattened restriction. The loss in bits is at most $\log_2(K+1)$. First let $n$ tend to infinity at fixed $\epsilon$ and then take $\epsilon$ to zero, using compactness each time. This proves necessity also in the presence of both errors. In particular the preorders agree on these source-to-target comparisons.

### A small separation from tests using only flattening ranks

For $C=\left(\begin{smallmatrix}1&1&1\\1&0&0\end{smallmatrix}\right)$, all flattenings meet the rank requirement for $X_{2,2}$. The source ranks are $2,2,3,3$ on singleton cuts and $2,4,4$ on two-two cuts. The target ranks are $2,2,2,2$ and $1,4,4$ respectively. Put $L=\log_2 3$ and let $t$ be the probability of the row of degree one. The row entropy is $H_2(t)$, the binary entropy, and the joint entropy is at most $H_2(t)+(1-t)L$. Hence
$$
\gamma\ge\max(1-H_2(t),2-H_2(t)-(1-t)L).
$$
These curves cross at $t_*=1-1/L$. The first dominates and decreases on the left, the second dominates and increases on the right, since the joint entropy bound is maximized at $1/4<t_*$. Taking $t=t_*$ and uniform within the other row achieves the joint entropy bound. The column entropy is at least its conditional entropy $(1-t_*)L=1$. Thus $\gamma_{\min}=1-H_2(t_*)\simeq0.05004447$, even with both errors. The unassisted sum rate still equals $2$.

For completeness the unassisted upper boundary, from left to right in $(R_1,R_2)$, consists of
$$
\begin{array}{ll}
(r,L),&0\le r\le 1/3,\\
(b,H_2(b)+1-b),&1/3\le b\le1/2,\\
(r,2-r),&1/2\le r\le H_2(1/4),\\
(H_2(t),(1-t)L),&1/4\le t\le1/2 .
\end{array}
$$
For the first two pieces take the first column mass $b=1/3$ or $b$ as indicated, split it evenly and distribute the remainder equally over the other columns. The column and joint entropies for actual first-column mass $b'$ are bounded by $H_2(b')+1-b'$ and $H_2(b')+1$. For $b'\ge b\ge1/3$ use the decreasing first bound. For $b'<b\le1/2$ use the increasing second bound and subtract $b$. The third piece uses the uniform support distribution. On the fourth piece row entropy at least $H_2(t)$ forces the actual singleton-row mass to be at least $t$, so the decreasing joint entropy bound applies. Equal conditional weights in the row of degree three attain it.

## 9. Two consequences at the square

**A readable pair with arbitrary blocks.** If $U=\sum_{i=0}^{q-1}|i,i\rangle\otimes B_i$ with every $B_i$ an invertible $q$-by-$q$ matrix, the proof in §2 is unchanged. In particular $X_{q,q}\lesssim U$. This includes all integral perturbations congruent to $X_{q,q}$ modulo two preserving the equality of the first pair of indices, since the blocks are then identities modulo two. Either pair can be used. Every class in [Eto, Problem 7.13](https://hexagonmath.org/pdf/2612.04265v1#page=35) consequently has square value $4\ln q$ on these perturbations, by monotonicity for asymptotic restriction and the matching upper bound of Theorem 7.7.

**An algebraic obstruction to lifting the edge sum.** In the order $a,a',b,b'$ let
$$
W_q(i,i',j,j')=[i=j][i'=j']+[i=j'][i'=j].
$$
[Eto, Remark C.16](https://hexagonmath.org/pdf/2612.04265v1#page=62) rules out an integral representative congruent to $X_{q,q}$ modulo two in the rational orbit of $W_q$ for $q\ge11$ and asks for an algebraic explanation. Here is one for **every $q\ge3$**, even with singular maps. Fix the output indices at $a,a'$ to zero. Each edge pairing leaves an outer product on $b,b'$. The resulting matrix has rank at most two. If the output were integral and congruent to $X_{q,q}$, the matrix would be an identity modulo two and hence have odd determinant, impossible for $q\ge3$. Only the total output needs to be integral. At $q=2$ flipping the two bases at $a',b'$ gives $X_{2,2}+2|0101\rangle+2|1010\rangle$ as in [Remark 7.14](https://hexagonmath.org/pdf/2612.04265v1#page=36). This one-copy argument does not determine its square value.

## 10. Verification and scope

**Formal results.** The Lean 4.19.0 development with mathlib v4.19.0 starts from rational coefficient identities for four arbitrary local maps. It proves the following statements. The [module guide](README.md#reproduce-the-checks) links each claim to its source and gives commands for a fresh run.

- §§1 and 3, dense binary family. `Readable.eto_extraction_rate` proves the actual right-hand limit of the supremum in §1 for every nonzero rational $\kappa$. For unassisted extraction, `Readable.unassisted_all` proves for all integers $k\ge1$ and $n\ge (39k)^3+8(39k)^2$ that $X_{2^\ell,2^\ell}\le T_\kappa^{\otimes n}$ for some $\ell$ with $kn\le(k+1)\ell$. The fixed-$n$ supremum with $J=1$ tends to two by `Readable.unassisted_limit`. No spectral duality, copying inequality or external paper is assumed by the formal proof.
- §4. `ExactExtraction.three_copy_optimum` gives both directions of Theorem 2. `Readable.bridge` proves equivalence between the two coordinate definitions, and `Readable.signed_three` gives Theorem 2 in precisely the same restriction model as the limit. The finite proof of the cube obstruction uses 30 pairs of linear forms and kernel reduction over $3^8$ colourings. The geometric proof above is another way to see that step.
- §5, signed construction. `Relabelled.original`, `Relabelled.exact_all` and `Relabelled.cheaper` certify the two-bit grouping, every coefficient of the $m$-fold identity with nonzero bounded dyadic weights and the strict inequality against the displayed binomial sum at $c=2$, for $m\ge1$.
- §9, second result. `EdgeSum.obstruction` and `EdgeSum.sharp` certify the obstruction for $q\ge3$ and the $q=2$ example.

**Choice of parameters in Lean.** For full support let $b'$ keep its index and let $b$ divide by $c_{gy}$. Use $2q$ inner nodes and shift each block's exponent by $3q^2$ to avoid negative powers. A common outer interpolation uses $6pq^2+1$ samples, extracting degree $3pq^2$. Composition sums over all three intermediate local indices. With $q=2^h$, $p=m=h$, $n=h^3$, the budget for full output $X_{2^n,2^n}$ is
$$
J=(2^h)^h\big(2^h(6h\,2^{2h}+1)\big)^h\le 2^{8h^2}.
$$
Taking $h=8k$ gives $J^k\le2^n$. The unassisted proof supplies these labels from extra inputs via the inverse of $C_\kappa$ when $\kappa\ne1$ and uses the identity when $\kappa=1$.

**Scope of checks.** The main conclusions depend only on `propext`, `Classical.choice` and `Quot.sound` under Lean's axiom inspection. The optional replay program sends the safe project declarations to the same kernel starting with upstream imports only. Readers should check the translation of the questions into the definitions. The spectral proof, the full sparse extension, the use of Eto's cluster-state identification, the other parameters in §5, §§6–8 and the first result of §9 are mathematical arguments outside the Lean verification.

The Python checks reconstruct the witness, enumerate finite affine obstructions, verify two-block formulas and contract small examples over the rationals. A negative test for premature reuse recovers a spurious coefficient $-45/2$. A separate rational interval calculation encloses the example in §8 by $0.0500444728116<\gamma_{\min}<0.0500444728118$. The plot samples are floating-point consistency checks only.

The work has not been independently refereed. No claim of priority or of solving Eto's general Questions 4.7 and 7.13 is made.

**Source versions.** OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/tree/main/preprints/Arithmetic-tensor-geometry-December-11-2026), 11 December 2026 release, manuscript dated 9 December. T. Eto, [The Integers We Thought We Knew](https://hexagonmath.org/pdf/2612.04265v1), Hexagon 2612.04265v1. This draft was prepared and checked by the same AI assistant.
