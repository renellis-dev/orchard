# A single paired frame for non-crossing entropy tests

**Orchard · Research note K · 28 December 2026 (UTC+8)**<br>
We give a minimax refinement of Gladden's all-frame description of the entropy region. At any one choice of weights one can use a single paired frame. In the rational case a rational frame suffices. Note L uses the resulting path formula to find the worst possible supply in arbitrary order. Logarithms are binary.

## 1. Statement and attribution

Let $\mathcal T$ be a tree of non-crossing cuts of a nonzero tensor $Y$. Place its sites at vertices, grouping the physical spaces at each vertex into $H_v$. A vertex with no sites has $H_v$ equal to the ground field. Every edge gives its cut by deleting the edge. Conversely a non-crossing family is represented by such a tree, using the hierarchy of shores avoiding a fixed site as in note A. Suppose there is at least one edge. Put $r_e=\operatorname{rank}_e Y$.

Use a **minimal** tree presentation of $Y$. On edge $e=vw$ take two dual spaces $V_{ve},V_{we}$ of dimension $r_e$. At each vertex the core is a multilinear map

$$
                  C_v:\prod_{e\ni v} V_{ve}\longrightarrow H_v.
$$

In dual bases at the two ends of every edge, sum the tensor product of the coefficient vectors over the common edge indices. This contraction gives $Y$. The presentation exists over the ground field. Root the tree, take the image of the flattening on each descendant side and express its basis in the physical space at that vertex tensored with the images at the children. These inclusions hold by intersecting the individual image conditions, as in [G, §2.1]. The root uses $Y$ itself. In any minimal presentation, opening an edge gives two injective half maps, because their contraction has rank $r_e$. The freedom of choosing bases on one side with dual bases on the other is precisely the change of coordinates on these images.

A **paired frame** $B$ is a simultaneous choice of these bases. Let $\Omega_B$ consist of assignments of one label $z_e$ to each edge for which every indicated local coefficient vector is nonzero. We do not test a sum of different contributions for cancellation. Every individual label extends to a full assignment, since on each side the corresponding half map is nonzero. In fact any supported local tuple extends, by doing this independently on the attached branches.

For weights $\theta_e\ge0$, $\sum_e\theta_e=1$, and a law $P$ on $\Omega_B$, write $P_e$ for the marginal of the edge index. Let $F^\theta$ be the non-crossing upper quantum functional in note A, defined by simultaneous Schur projections over $\mathbb C$.

**Theorem 1 (one frame for fixed weights).** For a nonzero rational tensor,

$$
               \log F^\theta(Y)
                   =\min_B\ \max_{P\ \mathrm{on}\ \Omega_B}
                                \sum_e\theta_e H(P_e).                  \tag{1}
$$

Here $B$ may range either over complex paired frames or over rational paired frames. The minimum is attained. It can depend on $\theta$. The complex formula is valid also for complex input, as shown in §§4--6.

The all-frame entropy region and its rationality are already in [G, Prop. 4.1]. The distinction is the order of the optimization. In [G] one tuple of decreasing lists must meet an intersection of conditions indexed by **every** frame. In (1) the adversary can choose a single frame first, and the probability law can depend on it. The interchange requires proof. For a star tree with one physical site on each pendant leaf this specializes to the support formulation, with any unweighted physical space retained at the center. The singleton result is due to Sakabe, Doğan and Walter [SDW]. For two consecutive path cuts compare [ALP, §8]. We make no claim of priority for those results or for spectrality [VZ, Thm. 6.8].

On a path, the internal cores specify ordinary bipartite graphs between consecutive layers. A pair of labels is joined if the physical vector at the pair is nonzero. There are no isolated vertices, by minimality. Thus (1) requires only the possible supports in a single copy and an entropy maximization on paths. The same basis of a layer is used contragrediently on the two adjacent cores. Independently minimizing the supports of the two cores would change the problem.

## 2. A proof using the all-frame theorem

A tuple $x$ consists of a decreasing probability list of length $r_e$ on each edge. Let $X$ be this compact convex product and put $f(x)=\sum_e\theta_e H(x_e)$. For a fixed frame define $D_B$ by the existence of a law on $\Omega_B$ with $P_e$ majorized by $x_e$ for each $e$. Equivalently one can take a law on each vertex support with matching edge marginals. Indeed, root the tree and first sample the root tuple, then each child tuple conditionally on the parent label. Values on null events are immaterial. The maximum of $f$ over $D_B$ is exactly the inner maximum in (1), by Schur concavity and by taking the sorted lists of the attained marginals. By [G, Prop. 4.1],

$$
                 \log F^\theta(Y)=\max_{x\in\bigcap_B D_B} f(x) .    \tag{2}
$$

One can use just rational frames in this intersection for rational input. These are the external inputs for the first proof.

Give the basis at each incidence $(v,e)$ real weights $a_{ve}(j)$. Call the choice feasible if for each supported tuple at $v$ the sum of the incident weights is at most zero. For $e=vw$ put

$$
           s_e(j)=a_{ve}(j)+a_{we}(j), \qquad
           L_s(x)=\sum_e x_e\cdot s_e^\uparrow,                     \tag{3}
$$

where the arrow means increasing rearrangement. Then $D_B$ is described by $L_s(x)\le0$ for every feasible choice in this frame. For necessity, average the local inequalities and use the minimum pairing of a decreasing list with an increasing one. For sufficiency, a disjoint product of the vertex marginal polytopes and the duplicated edge permutahedra can be strictly separated. The minimum of the separating functional on the latter set is (3). Subtract each vertex maximum from the weights at any one of its incidences. This gives feasible weights with $L_s(x)>0$. This is also the separation argument of [G, (4.2)].

**Lemma 2 (combining tests).** Given two feasible choices, possibly in different frames, and $0\le t\le1$, there is a feasible choice with

$$
                    L_{s_t}(x)\ge (1-t)L_s(x)+t L_{s'}(x)
                               \qquad(x\in X).                     \tag{4}
$$

Rational frames may be retained if both original frames are rational.

*Proof.* Regard weights at each incidence as a decreasing filtration: at threshold $a$ keep the span of basis vectors of weight at least $a$. A change to any adapted basis does not spoil feasibility, since a new vector of weight $a$ uses only vectors of weight at least $a$. At each incidence split the two filtrations in one basis. This can be done by lifting bases of the successive quotients of pairwise intersections, working from the smallest subspaces upwards. Equivalently adapt a basis on each graded piece of the first filtration to the second induced filtration and lift inside the required intersections. This argument is purely linear. Take the convex combination of the two lists **in this common basis**. The vertex inequalities still hold.

The two chosen bases at opposite ends of an edge need not be dual. Give the ends weights $a_i,b_j$ in their respective bases and let $D$ be their invertible pairing matrix. For $1\le k\le r_e$ the sum of the $k$ largest paired weights is

$$
     \max_{\substack{|I|=|J|=k\\ \det D_{I,J}\ne0}}
                  \left(\sum_{i\in I}a_i+\sum_{j\in J}b_j\right).   \tag{5}
$$

Indeed the right side is invariant under independent adapted basis changes. On exterior powers every new wedge of given weight is a sum of wedges of at least that weight, so a nonzero pairing requires such a nonzero old pairing. Use also the inverse changes. Dual adapted bases exist by simultaneously splitting one filtration and the annihilator flag of the other. In these bases $D=I$ and (5) follows.

In the two fixed common bases the right side of (5) is a maximum of affine functions of $t$, and the full sum is affine. Thus the sums of the $k$ smallest weights are concave. A dot product with a decreasing nonnegative list is a nonnegative combination of these sums. Return to dual adapted bases for each edge, retaining feasibility. This proves (4). $\square$

Let $\mathcal L$ be the cone of tests $L_s$ from all frames, prior to convexification. For fixed $x$ the infimum of $f(x)-L(x)$ over its convex hull is $f(x)$ on the intersection in (2) and minus infinity elsewhere, by scaling. The finite-dimensional convex minimax theorem, applied with the compact side $X$, gives

$$
       \log F^\theta(Y)=
       \inf_{L\in\operatorname{conv}\mathcal L}\
                   \max_{x\in X} (f(x)-L(x)).
$$

The function is continuous concave in $x$ and affine in $L$. By Lemma 2 each finite convex combination is dominated on all $X$ by a single feasible test from one frame. For that frame the maximum on $X$ is at least $\max_{D_B} f$ since $L_s\le0$ there. Conversely the maximum on the intersection is at most every such frame maximum. This proves (1). Only finitely many support patterns are possible, so a minimizing frame exists. $\square$

## 3. Evaluation and interpretation

For a rational input and a fixed tree, the supports achievable over $\mathbb C$ are determined by finitely many systems of polynomial equalities and inequations: introduce paired changes of basis with inverse equations, set the prohibited coefficient vectors to zero and require each remaining vector to be nonzero. The latter condition is a finite disjunction, or can use an auxiliary linear functional taking value one. Existence over $\mathbb C$ is decidable by elimination over the algebraic closure of $\mathbb Q$. This is a finite specification, with no efficiency assertion. It avoids testing solvability of arbitrary equations over $\mathbb Q$. Formula (1) does not assert that the change-of-basis matrices minimizing different weights can all be prescribed at once.

In particular the entire function of the weights of a given tree is obtained from a finite list of finite supports. On each support one maximizes a concave function of a probability vector. To approximate uniformly in the weights one may use distributions whose coordinates are multiples of $1/N$. Rounding a distribution on $s$ assignments changes total variation by at most $s/N$. On an alphabet of size $r$, two laws at total variation distance $\delta$ differ in entropy by at most $h_2(\delta)+\delta\log r$, by coupling with disagreement probability $\delta$ and revealing the disagreement indicator. Use $s/N<1/2$ when applying this bound uniformly. The optimizing value is Lipschitz in $\theta$ with respect to the sum norm, with constant $\max_e\log r_e$. Thus the formula gives convergent upper and lower estimates. It does not give a general equality decision at a transcendental boundary.

The next proof avoids the all-frame theorem. It is included to separate the role of the recent external input from the elementary part of the optimization and to cover complex input. It uses the representation-theoretic estimates and spectrality of [VZ]. For the application to rational stars, §§1--2 alone suffice.
## 4. An alternative proof by scaling the local cores

In §§4--6 work over $\mathbb C$ and let $U(Y)$ be the right side of (1). We prove that it is additive under tensor products in logarithmic units and then compare with simultaneous Schur dimensions. Assume first that all $\theta_e>0$. To fix the convention, the arguments of a core are vectors. A scaling $g$ acts by **precomposition** on each argument. A marginal of a multilinear map $B$ is the Gram matrix of its slices in one argument, divided by the squared norm of its coefficient array. We may choose any fixed Hermitian norm on the physical output.

### 4.1. Local scaling with flags

Let $B\ne0$ be a multilinear map with one finite dimensional argument space for each of finitely many indices $i$. Each space has fixed coordinate blocks. One may change basis inside blocks. Give its coordinates positive numbers $p_{ij}$ summing to one for each argument, in nonincreasing order within each block. A real filtration $d_i$ preserving the blocks means a filtration on each block, combined by direct sum. Define

$$
           [p_i,d_i]=\sum_j p_{ij}\,\widetilde d_{ij}
$$

in bases simultaneously splitting $d_i$ and the initial coordinate flags in the blocks. Here $\widetilde d_{ij}$ is the weight of the new basis vector at position $j$ in that flag. This is independent of the splitting, since the multiplicities are dimensions of successive intersection quotients. In particular only the initial subspaces ending at a drop of $p$ matter. Equivalently a subspace $L$ at a positive step of a filtration contributes, within a block of size $m$,

$$
            \mu_p(L)=\sum_{j=1}^m (p_j-p_{j+1})
                                  \dim(L\cap F_j),\quad p_{m+1}=0, \tag{6}
$$

where $F_j$ is the initial $j$-space. A general weighted flag is evaluated by its minimum times the total mass plus its nonnegative successive jumps times (6).

**Lemma 3.** The following two conditions are equivalent.

1. For every choice of block filtrations $d_i$ for which the sum of the weights on the support of $B$ is at most zero in adapted bases, $\sum_i[p_i,d_i]\le0$.
2. There are invertible blockwise upper triangular changes $g_i$ after which the diagonal blocks of every normalized marginal tend to the corresponding blocks of $\operatorname{diag}(p_i)$.

Here and below convergence means along a sequence. For two arguments compare the upper triangular scaling criterion of [Fr, Thm. 18]. We give the argument for the form needed here.

*Proof.* First assume 2. Pull the given flags back by the $g_i$. The numbers in (6) do not change. Choose orthonormal bases adapted to the pulled-back flags inside each block. Write $D_i$ for the Hermitian matrix of the weights in those bases. The squared coefficient law of the scaled form gives

$$
                \sum_i\operatorname{Tr}(\rho_i D_i)\le0,
$$

where $\rho_i$ are the normalized marginals, by the support condition. The matrix norms of the $D_i$ are bounded by the original weights. Replacing $\rho_i$ by $\operatorname{diag}(p_i)$ therefore gives error tending to zero. For each subspace $L$ in a block one has $\operatorname{Tr}(\operatorname{diag}(p)\Pi_L)\ge\mu_p(L)$, since the trace of a product of two orthogonal projectors dominates the dimension of their intersection. Expand by jumps, keeping the scalar term exactly. This proves 1.

Assume 1. With $B^g$ denoting precomposition, consider

$$
                   \Psi(g)=\log\|B^g\|_2-
                       \sum_{i,j}p_{ij}\log|(g_i)_{jj}| .
$$

We claim it is bounded below. Otherwise take a sequence tending to minus infinity, and in each block use a singular value decomposition $g=U\operatorname{diag}(2^{z_j})V^*$, with $z_1\ge\cdots\ge z_m$. Along a subsequence all left unitaries $U$ converge to $U_0$, with the limits taken separately in each block.

For each $j$ use the coordinates of $F_j$ in the limiting basis $U_0$. Choose a set $I_j$ of $j$ independent rows of these coordinates by scanning from the last row backwards and accepting a row whenever it increases the rank. The corresponding minors in the varying bases are bounded away from zero. The inverse $g^{-1}$ preserves $F_j$. Evaluating its volume factor on the first $j$ coordinate vectors by this minor gives

$$
                \sum_{a=1}^j\log |g_{aa}|
                         \le \sum_{b\in I_j}z_b + O(1).
$$

Indeed the inverse multiplies the volume by $\prod_{a\le j}|g_{aa}|^{-1}$ and the indicated exterior coefficient before the final unitary has size at least a constant times $2^{-\sum_{b\in I_j}z_b}$. The number of accepted rows among $1,\ldots,h$ equals $\dim(F_j\cap U_0 F_h)$, by subtracting the rank on the last $m-h$ rows from $j$. Hence the sum on $I_j$ is the weight of $F_j$ in the filtration $d$ with basis $U_0$ and weights $z$. Multiplying by $p_j-p_{j+1}$ and summing bounds the weighted diagonal term by $[p,d]+O(1)$ per block.

Every nonzero coefficient vector in the limiting bases retains norm bounded below along the subsequence. Let $M$ be the maximum sum of the $z$'s on this limiting support, using the current singular values. Then $\log\|B^g\|_2\ge M-O(1)$ since the rightmost unitaries do not affect the norm. Subtract $M$ from the weights of one argument. Condition 1 now implies $\sum_i[p_i,d_i]\le M$. The bounded errors are independent of the singular values, contradicting $\Psi\to-\infty$.

Finally let $g$ approach the finite infimum. For fixed blockwise upper triangular $A_i$, vary $g_i$ on the right by $\exp(tA_i)$. The derivative of $\Psi$ at zero is

$$
        \frac{1}{\ln 2}\operatorname{Re}\sum_i
          \operatorname{Tr}\big((\rho_i-\operatorname{diag}(p_i))A_i\big).
$$

The second derivative on $|t|\le1$ is bounded independently of $g$: normalize the starting array to norm one and use compactness and invertibility of the fixed variations. Consequently all these first derivatives tend to zero, or a small step of fixed size and appropriate sign would go below the infimum. Testing diagonal and strictly upper triangular real and imaginary units and using Hermitian symmetry proves 2. $\square$

### 4.2. A criterion for optimal weights

Use feasible incidence filtrations $a$ as in §2. Define

$$
              J(a)=\sum_{e=vw}\theta_e
                 \log\sum_j 2^{-(a_{ve}(j)+a_{we}(j))/\theta_e}.    \tag{7}
$$

This uses paired adapted bases. The multisets are intrinsic by (5). Then $U(Y)=\min_a J(a)$. The upper bound on $U$ supplied by each feasible $a$ follows from the entropy variational formula and the nonpositive total weight of each assignment.

For the converse choose a minimizing frame and a maximizing law there. Write $p_e$ for the marginals. Every $p_e$ has full support, since mixing in a missing label with a small probability $\epsilon$ gains a positive multiple of $\epsilon\log(1/\epsilon)$ and loses at most $O(\epsilon)$ elsewhere. This uses the extension of each label and strict positivity of the weights. The derivative towards each point mass says that

$$
               c_e(j)=-\theta_e\log p_e(j)-\theta_e H(p_e)
               \quad\text{satisfies}\quad
                    \sum_e c_e(z_e)\le0\quad(z\in\Omega_B).
$$

Split each $c_e$ between its ends. Root the tree, and for an edge leading from a child towards its parent put $m_e(j)$ equal to the largest sum of the $c$'s on the child's branch, including the value on that edge, conditional on label $j$. Give the parent $m_e(j)$ and the child $c_e(j)-m_e(j)$. The defining maxima give the local inequalities, including at the root. Substitution gives equality in (7). These choices of $a$ have nonzero tight part at each vertex, since an assignment in the maximizing law has total weight zero and every vertex weight is nonpositive.

For any feasible $a$, take paired adapted bases. Write $p_e$ for the normalized list of the exponential weights in (7). Form a new local core $B_v$ with just the entries of $C_v$ whose incident weights sum to zero. Its arguments are the associated graded spaces, with one block per local weight. This is well defined: changing a lift by a vector of higher weight gives zero on a tight tuple. Within a block of weight $a$ at one end, the order of decreasing $p_e$ is the order of **increasing** opposite weight. The initial flag up to an opposite weight $b$ is induced on this block by the annihilator of the opposite subspace of weights strictly above $b$. These descriptions agree in paired bases. For a tight core the marginal blocks at different levels of one argument have zero mutual entries, since fixing all other levels determines the remaining one.

**Lemma 4.** At a minimizer of (7) with nonzero tight cores, every $B_v$ satisfies Lemma 3 with the above blocks and weights. Conversely this condition suffices for minimality.

*Proof.* For necessity perturb the filtration at a single vertex inside each weight level by $\epsilon d$ for small positive $\epsilon$, where $d$ satisfies the local support condition of Lemma 3. The strict inequalities persist and the tight ones remain feasible. The right derivative of $J$ is minus the sum of $[p_e,d]$ over this vertex. Thus it is nonnegative at a minimum.

For clarity we justify this derivative and its simultaneous version. Combine the old and a competing system of filtrations as in Lemma 2. For sufficiently small $t>0$ the levels at each incidence are in lexicographic order of old weight, then increment. Opposite flags have paired splitting bases for these refinements, independent of small $t$. In such bases the old levels are also split and every paired sum is affine in $t$. On a fixed old block the increments split the induced filtration there. Their pairing with the old opposite levels is exactly the bracket in Lemma 3 by the annihilator description. Ties of the old opposite weight give equal $p_e$, so its own refinement has no effect on this bracket. Differentiating (7) gives the negative sum of the brackets over all changing incidences. This also applies to an arbitrary one-vertex refinement by lifting bases of the graded pieces.

For sufficiency observe that $J$ along this interpolation is convex. Indeed for any edge its summand equals the maximum over decreasing probability lists $x$ of $\theta_e H(x)-x\cdot s_e^\uparrow$. The second term is convex in the interpolation parameter by (5). At each vertex the increments on the old graded pieces satisfy the support condition for $B_v$, because in joint local splitting bases both original systems are feasible. Lemma 3 makes the right derivative nonnegative. Convexity proves global minimality. $\square$
## 5. Product stability

Take two nonzero complex tensors on the same tree. Their minimal presentations multiply to a minimal one, since the ranks multiply. In paired bases for minimizing systems from §4.2, add incidence weights on tensoring. The system is feasible and the lists $p_e$ of (7) multiply coordinatewise on pairs of indices. The tight core of the product is the tensor product of the tight cores: equality in a sum of two nonpositive costs requires equality in both.

The local approximate scalings furnished by Lemma 3 for each factor tensor together. They preserve the individual pairs of levels, hence preserve their sum. In a fixed sum level, an entry of a tensor product of the upper triangular matrices can be nonzero only when the row has product probability at least that of the column. Within ties use lexicographic order in the factors, ordering each factor by probability within its own block. This makes the product upper triangular in the required order. The normalized marginals tensor together. They converge to the diagonal product laws, since the off-block entries in each factor vanish even after the blockwise changes. This proves condition 2 also on the possibly larger blocks formed by summing levels. Lemma 4 proves optimality. As the value of (7) adds for this choice,

$$
                     U(Y\otimes Z)=U(Y)+U(Z).                       \tag{8}
$$

The tensor product here groups corresponding sites. No multiplicative assertion about individual maximizing laws in a fixed, arbitrary frame was used.

## 6. Comparison with the Schur test

We use [VZ, Thm. 6.8] and the rank and multiplicity bounds stated in note A, §4. First fix a frame in a minimal presentation. Group the summands for the $n$-th power by the empirical counts of the labels at each edge. There are polynomially many such groups. At a fixed tuple of counts the rank at edge $e$ is bounded by the number of words of its prescribed type, at most $2^{nH(P_e)}$. Indeed fixing the word there separates the remaining sums on the two sides. A nonzero group has some assignment of words with all local coefficients nonzero, so the list of marginals is obtained from the empirical law of $n$ elements of $\Omega_B$. The spectral point is bounded by the product of cut ranks with weights $\theta$. Subadditivity on tensor sums, followed by taking $n$-th roots, proves $\log F^\theta(Y)\le U(Y)$.

For the reverse bound we construct a frame on $Y^{\otimes n}$. Use a root and orient all edges towards it. For an edge $e$ the space $W_e$ of messages to the parent is the space of linear tests on the child side modulo those annihilating the flattening. Tests on the physical space of a vertex and messages from its children combine by a surjective linear map on their tensor product into $W_e$. At the root the target is the scalar field. This is well defined because any child test annihilating the corresponding flattening gives zero with arbitrary tests on the complementary sites. Ordinary product tests span, giving surjectivity. These are the minimal cores with the outgoing coordinate leg dualized.

At power $n$ these message spaces are $W_e^{\otimes n}$ and carry the simultaneous permutation action. Each local map is equivariant for simultaneous permutation of its inputs. Thus projecting a physical descendant side to a Schur type is equivalent, on evaluating a full collection of tests, to applying the corresponding central projection to the message on that edge. One can first insert projections at lower edges and then at their ancestors by equivariance. The projections on a physical side and its dual agree by invariance under inversion of the character. A tuple is present precisely when the resulting root evaluation is nonzero for some tests, by spanning.

Put $d_\lambda=\dim[\lambda]$. For every assignment of Schur types below and including $e$, take the span of messages produced with those projections inserted. Assign to this space the sum of $\theta_f\log d_{\lambda_f}$ on its branch, including $e$. At $e$ and for each prescribed $\lambda_e$, filter its isotypic space by taking, at threshold $a$, the sum of the message spaces with that type and assigned sum at least $a$. The whole isotypic space occurs at the lowest threshold, by resolving identities on descendants and using surjectivity. Choose a basis adapted to these nested subspaces, and label each basis element by the largest threshold $a$ to which it belongs.

Consider a nonzero core coefficient in these bases. The threshold of its outgoing element, of type $\lambda_e$, is at least the sum of the incoming thresholds plus $\theta_e\log d_{\lambda_e}$. Indeed expand each incoming vector in messages from the defining subspaces, use multilinearity and project the outgoing result to its indicated isotype. The resulting vector lies in the asserted threshold space. A nonzero coordinate in an adapted basis therefore satisfies the bound. At the root the same argument says that the sum of the incoming thresholds is at most

$$
          M_n=\max_{\lambda\ {\rm present\ at}\ n}
                          \sum_e\theta_e\log d_{\lambda_e}.
$$

In particular every supported assignment has total isotype score at most $M_n$, even if some paths would cancel in the contraction.

Each edge has polynomially many types and at most a polynomial times $d_\lambda$ basis vectors of any type $\lambda$. Splitting the entropy into that of the type and that of the coordinate conditional on the type now gives

$$
             nU(Y)=U(Y^{\otimes n})\le M_n+O(\log(n+1))
                                \le n\log F^\theta(Y)+O(\log(n+1)).
$$

The last inequality follows directly from the entropy upper bound on Specht dimensions and the definition of $F^\theta$. This proves (1) over the complex numbers. Vanishing weights follow by continuity on the simplex. The right side is a minimum over a finite list of supports, and the Schur side is a supremum of linear functions with uniformly bounded slopes. For equality with rational paired frames on rational inputs, §2 uses [G]. $\square$

## 7. References and scope

The formula concerns the **upper** non-crossing quantum functional. It makes no assumption about the corresponding lower functional. The product proof uses the tree at three separate points: joining marginal laws, distributing the costs among the two ends of every edge, and factoring sums after fixing one word. It does not extend by this reasoning to arbitrary crossing cuts.

- [G] Mark Gladden, [Congruence precision and entropy loss on a tree of tensor cuts](https://hexagonmath.org/pdf/2612.07171v1#page=11), §2.1 and Proposition 4.1, including the rational frame assertion.
- [VZ] Péter Vrana and Jeroen Zuiddam, [The asymptotic spectrum of tensors is connected](https://arxiv.org/pdf/2611.34664#page=49), §6.
- [SDW] Keiya Sakabe, M. Levent Doğan and Michael Walter, [Strassen's support functionals coincide with the quantum functionals](https://arxiv.org/pdf/2601.21553), Theorems I.3--I.4 and the support formulation.
- [Fr] Cole Franks, [Operator scaling with specified marginals](https://arxiv.org/pdf/1801.01412#page=9), Definition 11 and Theorem 18.
- [ALP] Josh Alman, Baitian Li and Kevin Pratt, [The edge of the asymptotic spectrum of tensors](https://arxiv.org/pdf/2604.01386#page=54), §8.
- [YG] Ruiqing Yan and Ting Gan, [Exact entanglement distillation with separated helpers](https://hexagonmath.org/pdf/2612.06436v1), Appendix B, and [Approximate slice rank at finite and infinite places](https://arxiv.org/pdf/2612.27001v1), §§2--4. The weighted one-copy and precision formulas in these papers and [G] are related antecedents. We do not impose a success probability or compute a local precision exponent in (1).
