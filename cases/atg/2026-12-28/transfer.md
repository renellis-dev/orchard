# Simultaneous Schur-type transfer in arithmetic tensor geometry

**Orchard · Research note A · 28 December 2026 (UTC+8)**<br>
Working manuscript. All claims below labelled as contributions are proposed here and have not had independent review. Reference labels refer to the bibliography at the end. All logarithms in this note are binary.

## 1. The problem and the answer obtained here

Question 4.13 in [E, p. 25] asks whether two orders on rational tensors of order at least three coincide. The inclusion from exact asymptotic restriction to the modular order is known. We prove the converse on an infinite subsemiring in every order, including pairs of arbitrarily large local ranks. We also prove it for arbitrary targets whenever the singleton and pair flattenings of the supply have rank at most two (Theorem D, §5.3). The main tool is a necessary condition for the modular order on **all** rational tensors. It controls a whole tuple of Schur types at once. In particular it incorporates every non-crossing upper quantum functional of [VZ] into the modular spectrum.

Use the legwise tensor product and the direct sum on every leg. Write $X$ for the target and $Y$ for the supply. Fix $k\ge 2$ and positive finite leg dimensions. We work with integral representatives of nonzero rational tensors. Clearing denominators is harmless for the orders on rational isomorphism classes in [A, E]. Equivalently, fix those representatives throughout. An exact conversion on power $n$ uses

$$
 X^{\otimes n}=P=\sum_{j=1}^{J}
   (A_{j,1}\otimes\cdots\otimes A_{j,k})Y^{\otimes n}
$$

over $\mathbb Q$. In a modular conversion at precision $c\in\mathbb Z_{>0}$ one instead has

$$
 X^{\otimes n}=P+2^{cn}Z+L,\qquad
 Z\ \text{integral},\qquad \|L\|_\infty\le 2^{-cn},                 \tag{1}
$$

where the maps are dyadic, with absolute values and reduced denominators bounded by $2^{Hn}$. Both errors can occur in the same entry. We take $H$ to be an integer by rounding it up. There is no restriction on $Z$.

For a copy exponent $\gamma\ge0$, require that for every $\varepsilon>0$ and, in the modular case, every $c$, all sufficiently large $n$ admit such a conversion with $J\le 2^{(\gamma+\varepsilon)n}$. The constant $H$ may depend on all the fixed data, including $\varepsilon,c$, but not on $n$. At exponent zero the two orders are denoted $X\lesssim Y$ and $X\preceq_{\rm M}Y$, respectively. The infima of achievable exponents are denoted $e_{\rm ex}, e_{\rm M}$. The convention is that at least one copy is available. The statements below use no assertion about the complexity of finding the maps.

For each cut choose the shore $S\subset[k]$ missing leg $k$. A non-crossing family becomes a **laminar** family $\mathcal B$ of nonempty sets, meaning any two are disjoint or one contains the other. Put $l=|\mathcal B|\ge1$. For a partition $\nu$ of $n$, let $P_{S,\nu}$ be the central isotypic projection for simultaneously permuting the $n$ positions in the legs in $S$. It acts by the identity on the complement. Let $d_\nu=\dim[\nu]$ be the Specht dimension. For a tensor $T$, call a tuple $\lambda=(\lambda_S)_{S\in\mathcal B}$ **present** at $n$ if

$$
 T_\lambda=\left(\prod_{S\in\mathcal B}P_{S,\lambda_S}\right)T^{\otimes n}\ne0 .
$$

The projections commute. For $S\subset R$, the central projection on $S$ commutes with each simultaneous permutation on $R$. Each projection also commutes with simultaneous permutations on **all** legs.

**Theorem A (finite transfer).** For fixed integral $X$ and fixed formats, there is an integer $c_0$ independent of the maps. For each $H$ there is a polynomial bound $C(n,H)$ such that, for any conversion (1) at $c\ge c_0$ and every tuple $\lambda$ present for $X$, there is one tuple $\mu$ present for $Y$ at the **same power**, with

$$
                  d_{\mu_S}\ \ge\ \frac{d_{\lambda_S}}{J C(n,H)}
                     \quad\text{for every }S\in\mathcal B .          \tag{2}
$$

In particular $H$ is allowed to be much larger than $c$. The bound is polynomial jointly in $n,H$ when all formats are fixed.

For a probability distribution $\theta$ on $\mathcal B$ define

$$
 \log F^\theta(T)=\sup_{n,\lambda\ {\rm present}}\
                       \sum_{S\in\mathcal B}\theta_S H_2(\lambda_S/n)
$$

for $T\ne0$, where $H_2$ is Shannon entropy in bits, and set $F^\theta(0)=0$. This is the upper quantum functional of [VZ, §6.7], not a formula using reduced states of a single vector.

**Theorem B (modular monotonicity).** Every such $F^\theta$ satisfies

$$
                      F^\theta(X)\le 2^{e_{\rm M}(X,Y)}F^\theta(Y). \tag{3}
$$

Thus each of the spectral points in [VZ, Thm. 6.8] restricts to a modular spectral point on rational tensors. In particular all singleton quantum functionals obey both errors at once, in all orders.

**Theorem C (a complete test on a subsemiring).** Let $k\ge3$, and let $W_k$ have an entry $1$ at each binary word of weight one and vanish elsewhere. Set $c_k=2^{h_2(1/k)}$, with $h_2$ binary entropy. For nonzero polynomials $p,q\in\mathbb Z_{\ge0}[x]$, with integers evaluated as diagonal tensors,

$$
 \begin{aligned}
 p(W_k)\preceq_{\rm M}q(W_k)
   &\ \Longleftrightarrow\ p(W_k)\lesssim q(W_k)\\
   &\ \Longleftrightarrow\ p(x)\le q(x)\quad(c_k\le x\le2),\\
 e_{\rm M}(p(W_k),q(W_k))
   &=e_{\rm ex}(p(W_k),q(W_k))
     =\max\left(0,\log\max_{x\in[c_k,2]}\frac{p(x)}{q(x)}\right).    \tag{4}
 \end{aligned}
$$

The tensor $W_k$ here is the standard $k$-party W tensor. It is different from the four-leg tensor denoted $W'_2$ in [E, §7].

## 2. A bounded-height lemma for a tree of cuts

Write $V_i=(\mathbb Q^{a_i})^{\otimes n}$ for the target spaces, $V_S=\bigotimes_{i\in S}V_i$, and $D=\prod_i a_i$. Use the coordinate pairing, identifying rows and columns when taking orthogonal complements. Let $M=\max(1,\|X\|_\infty)$ and choose $c_0$ by

$$
                          2^{c_0}>D^{l+1}M.                        \tag{5}
$$

**Lemma 1.** Suppose (1) holds with $c\ge c_0$ and

$$
                P\in \sum_{S\in\mathcal B} U_S\otimes V_{S^c}.
$$

Assume $U_S$ is spanned by at most $r_S$ integer columns with entries at most $2^B$ in absolute value, $B\ge0$. Then

$$
 X^{\otimes n}=\sum_{S\in\mathcal B} Z_S,\qquad
              \operatorname{rank}_{S|S^c}(Z_S)\le b\,r_S,\qquad
 b=\left\lceil B+(l+2)n\log D+2\right\rceil .                       \tag{6}
$$

No height bound on the $Z_S$ is asserted.

*Proof.* We first recall the elementary subset-sum argument used for single factors in [G]. Given $m$ independent integer rows, form the $2^m$ sums obtained by coefficients from $\{0,1\}$. If the $r$ pairings with prescribed columns take at most $2^{br}$ joint values, some fiber has size at least $2^{m-br}$. Subtract a single member from the others. The resulting vectors have coefficients in $\{-1,0,1\}$, annihilate the prescribed columns and span dimension at least $m-br$. Indeed an affine space of dimension $t$ in $\mathbb Q^m$ contains at most $2^t$ binary words, by projecting onto $t$ independent coordinates. If the bound is negative it has no content.

Process the sets from smallest to largest. For $S$ let $B_S$ be the row space formed by tensoring the already chosen row spaces $W_C$ for its maximal proper children $C$ with the full coordinate row spaces on uncovered legs of $S$. Take the product basis. Write $s(S)$ for the number of nodes in the subtree rooted at $S$, including itself. By induction every product row has entries at most $D^{n(s(S)-1)}$ in absolute value. Its basis has size $m\le D^n$. Every subset sum has entries at most $D^{ns(S)}$. Its pairing with any of the indicated columns has absolute value at most $2^BD^{n(s(S)+1)}$, so there are at most $2^b$ possibilities per column. Apply the preceding argument and choose a basis from the differences. This yields

$$
 W_S\subset B_S\cap U_S^\perp,\quad
 \dim B_S-\dim W_S\le b r_S,\quad
 \|\text{each chosen row}\|_\infty\le D^{ns(S)} .
$$

The same estimates include zero spaces. Tensor the maximal $W_S$ and the remaining coordinate rows to obtain $W_{\rm top}$. Its product basis consists of integer rows $w$ with $\|w\|_\infty\le D^{nl}$. Every such row annihilates every summand $U_S\otimes V_{S^c}$ because the construction retains all lower-level annihilations. Thus

$$
 \langle w,X^{\otimes n}\rangle-2^{cn}\langle w,Z\rangle=\langle w,L\rangle .
$$

The left side is integral and the right side has absolute value at most $D^{(l+1)n}2^{-cn}<1$. Also $|\langle w,X^{\otimes n}\rangle|\le D^{(l+1)n}M^n<2^{cn}$. Therefore $\langle w,X^{\otimes n}\rangle=0$.

To unpack this last vanishing, put $E_S=B_S\cap W_S^\perp$, of dimension at most $br_S$. Then $W_S^\perp=B_S^\perp+E_S$. The orthogonal complement of a product of row spaces is the sum obtained by replacing one factor by its orthogonal complement and allowing full spaces on all other factors. This follows by extending a basis in each factor. Applying this identity down the tree gives

$$
 W_{\rm top}^\perp\ \subseteq\ \sum_S E_S\otimes V_{S^c}.
$$

Membership of $X^{\otimes n}$ is precisely the required decomposition. $\square$

The **order of operations** matters. We use integer combinations with bounded entries before taking any inverse or projecting to a Schur type of the target. Simply applying a rational idempotent to (1) could destroy the error bounds.
## 3. A rank obstruction for invariant tensors

All arguments in this section are over $\mathbb C$. Field extension does not change the ranks in (6). Let $G=\mathfrak S_n$ act by the simultaneous permutations used above and put $u=2+\lceil n\log D\rceil$.

**Lemma 2 (eliminating a summand).** Suppose $T$ is invariant under $G$ and $(\prod_S P_{S,\lambda_S})T\ne0$. For every decomposition $T=\sum_S T_S$ there is some $S$ with

$$
             \operatorname{rank}_{S|S^c}(T_S)
                       \ \ge\ d_{\lambda_S}/(2u^l).                 \tag{7}
$$

*Proof.* First suppose $U$ is a subspace of a $\nu$-isotypic unitary representation with $\dim U<d_\nu/2$. The average of the orthogonal projections onto $gU$ commutes with $G$ and has trace $\dim U$. Each nonzero eigenspace is invariant and has dimension at least $d_\nu$. Hence the average has operator norm less than $1/2$. For any current subspace $I$ the average of $\dim(I\cap gU)$ is at most

$$
       \mathbb E_g \operatorname{tr}(\Pi_I\Pi_{gU})\le \tfrac12\dim I .
$$

Here each common orthonormal vector contributes one to the trace and the remaining terms are nonnegative. Starting from a space of dimension at most $D^n$, a greedy choice gives at most $u$ translates with intersection zero. Equivalently one can start with $U$ itself and keep the identity translate.

Assume every rank violates (7). Process nodes in order of increasing size. After $j$ nodes, maintain a decomposition of the invariant tensor obtained by applying just those $j$ central projections. It has terms on the remaining cuts, each with rank at its own cut at most $u^j$ times its original rank. At the next set $S$ apply $P_{S,\lambda_S}$ to this identity and denote the result by $z$. This cannot increase any of the remaining ranks. Indeed $S$ is contained in or disjoint from each later node, so the operator acts on just one side of its cut. The $S$-support $U$ of the current $S$-term lies in the $\lambda_S$-isotypic space and has dimension less than $d_{\lambda_S}/2$.

Choose $g_1,\ldots,g_m$, $m\le u$, with $\bigcap_i g_iU=0$. On $V_S$ take $Q_i$ to be the orthogonal projection with kernel $g_iU$. The stacked map $v\mapsto(Q_i v)_i$ is injective, so there are linear maps $L_i$ with $\sum_i L_iQ_i=I$. Since $z$ is invariant,

$$
 z=\sum_{i=1}^m ((L_iQ_i)_S\otimes I_{S^c})\,g_i z .
$$

Each translated $S$-term disappears. Each other term is transformed by local permutations followed by a map on $S$, preserving the rank bound on its own cut. Grouping the at most $u$ copies per remaining cut gives the induction step. Only the sum needs to be invariant. At the last step the decomposition is empty, contradicting the nonzero joint projection. $\square$

This is a simultaneous obstruction. It does not follow by lower bounding the ranks of the whole tensor on the separate cuts. The use of translates is related to the irreducible-support argument in [VZ, §6], but here one removes terms of a sum on different cuts.

## 4. From ranks to the spectrum

Write $a'_i$ for the supply leg dimensions and $D'=\prod_i a'_i$. Three standard consequences of the representation theory used in [VZ, §§5–6] are useful. On $(\mathbb C^m)^{\otimes n}$ only partitions with at most $m$ rows occur, hence at most $(n+1)^m$ partitions. The rank of $P_\nu$ is at most $(n+1)^{m^2}d_\nu$ by Schur–Weyl duality and the polynomial dimension bound on the multiplicity space. Finally

$$
 d_\nu\le \binom{n}{\nu_1,\ldots,\nu_m}\le 2^{nH_2(\nu/n)} .
$$

For the first inequality, a standard tableau is determined by the row of each entry. We also need integrality. The projection on the $S$-block is

$$
 P_{S,\nu}=\frac{d_\nu}{n!}\sum_{\sigma\in\mathfrak S_n}
                      \chi_\nu(\sigma^{-1})\,\pi_S(\sigma).
$$

The characters are integers, for example from the rational Specht construction and algebraic integrality. The projector is orthogonal in the word basis. Thus $n!P_{S,\nu}$ has integer entries bounded by $n!$.

*Proof of Theorem A.* Define

$$
 \begin{split}
 B &= n\lceil\log (n+1)\rceil + n\lceil\log D'\rceil+2kHn,\\
 K'&=(n+1)^{D'+(D')^2},\qquad C(n,H)=2u^l bK',
 \end{split}                                                       \tag{8}
$$

with $b$ from Lemma 1. These bounds are dominated by polynomials. One may replace each $n$-dependent ceiling of a logarithm by an integer polynomial upper bound.

Fix $\lambda$ present for $X$ and suppose no $\mu$ works. Resolve $Y^{\otimes n}$ into the sum of its nonzero joint projections. Each projected term fails (2) at some cut $S$. Since the projections commute, the term lies in the image of the single projection $P_{S,\mu_S}$ on that block tensored with the complementary space.

For each $S$ form $U_S$ as the sum, over the $J$ maps and over all supply partitions $\nu$ satisfying $d_\nu<d_{\lambda_S}/(JC(n,H))$, of the spaces

$$
                  A_{j,S}\operatorname{im}P_{S,\nu},
           \qquad A_{j,S}=\bigotimes_{i\in S} A_{j,i}.
$$

It follows that $P\in\sum_S U_S\otimes V_{S^c}$. Integer generators are the columns of $2^{|S|Hn} A_{j,S}(n!P_{S,\nu})$. Each entry is bounded by $(D')^n 2^{2|S|Hn}n!\le2^B$. We select independent columns, with no row reduction affecting their entries. Their number satisfies

$$
              r_S< JK'\frac{d_{\lambda_S}}{JC(n,H)} .
$$

This strict inequality also holds if the set of small partitions is empty. Lemma 1 now gives a decomposition with every rank strictly below $d_{\lambda_S}/(2u^l)$, contradicting Lemma 2 for $T=X^{\otimes n}$. $\square$

*Proof of Theorem B.* The external input here is [VZ, Thm. 6.8]. It proves that $F^\theta$ is an ordinary spectral point over $\mathbb C$ and is bounded by the weighted product of cut ranks. For the target let $K=(n+1)^{D+D^2}$ and use only tuples present at $n$. Tensor addition is a restriction of direct sum. Applying the cited theorem and the rank estimate to each term gives

$$
 \begin{split}
 F^\theta(X)^n
    &\le \sum_\lambda F^\theta(X_\lambda)
     \le K^{l+1}\max_\lambda\prod_S d_{\lambda_S}^{\theta_S}\\
    &\le K^{l+1} J C(n,H)\max_\mu \prod_S d_{\mu_S}^{\theta_S}
     \le K^{l+1} J C(n,H) F^\theta(Y)^n .                           \tag{9}
 \end{split}
$$

The middle step uses a single witness $\mu$ for the maximizing $\lambda$. The last step is the definition of the functional and $d_\nu\le2^{nH_2(\nu/n)}$. Fix precision (5), an achievable exponent and $\varepsilon$. The height constant is now fixed. Take $n$-th roots, then send $\varepsilon$ to zero and take the infimum in the exponent. This proves (3). The zero cases of ordinary monotonicity extend as usual. In particular the zero supply cannot supply a nonzero integral target in (1) at (5), by the same integer argument on individual coordinates. $\square$

**Stronger consequence.** For fixed formats the hook formula gives

$$
 d_\nu\ge (n+m)^{-m(m-1)/2}(n+1)^{-m}2^{nH_2(\nu/n)}
$$

for partitions of length at most $m$. Indeed the numerator in the shifted Vandermonde formula is at least one after removing $n!$, the denominator is bounded by $\prod_i\nu_i!$ times $(n+m)^{m(m-1)/2}$, and the standard type-class lower bound applies. Thus (2) transfers the entropies of a *specified* tuple coordinatewise with loss $\log J/n+O_H(\log(n+1)/n)$. A separate maximization at each cut would not establish that assertion.
## 5. Exact evaluation on W polynomials

We record a general observation. Suppose the possible ordinary spectral values of a tensor $T$ over $\mathbb Q$ lie in $[a,b]\subseteq[1,\infty)$, and modular spectral points attain every value in this interval. Then (4) holds for $T$ with $[a,b]$ in place of $[c_k,2]$, provided the points used have the copy bound (3). Indeed evaluation on the semiring generated by $T$ is polynomial evaluation. Monotonicity gives necessity and Strassen's duality over $\mathbb Q$ [E, Thm. 2.10] gives sufficiency for the exact order, which implies the modular order by [E, Prop. 4.12].

For completeness let $r=\max(0,\log\max p/q)$ on the interval. For any integers $a_0\ge0,b_0>0$ with $a_0/b_0>r$ the comparison

$$
             p(T)^{\otimes b_0}\lesssim
              \langle 2^{a_0}\rangle\otimes q(T)^{\otimes b_0}
$$

holds by the same duality. For $n=mb_0+j$, $0\le j<b_0$, one can supply the remainder from a fixed finite number of copies of $q(T)^{\otimes j}$ by reducing that nonzero tensor to a scalar and expanding $p(T)^{\otimes j}$ into simple tensors. This gives $e_{\rm ex}\le r$. Conversely every exact conversion, or the bound (3) for a modular one, gives the corresponding lower bound.

Here is a direct height check for $e_{\rm M}\le e_{\rm ex}$, also explaining why the exponent extension is valid. Fix a single finite exact block of length $m_0$ with copy exponent within any prescribed tolerance of $e_{\rm ex}$. Tensor this *fixed* block and fixed remainder maps. The resulting rational maps on power $n$ have entries of size at most $2^{Cn}$ and there are at most $2^{Cn}$ copies, for a fixed $C$. Round each map entry to the nearest multiple of $2^{-Bn}$. At one output coordinate the total change is bounded by

$$
 2^{Cn}(D')^n\max(1,\|Y\|_\infty)^n\, k(2^{Cn}+1)^{k-1}2^{-Bn}
$$

by telescoping the $k$ factors. Choosing $B$ large in terms of $C,c$ and the formats gives the low error in (1), with $Z=0$ and linear height. The bounded remainders cost $o(n)$ bits in the copy count. Let the tolerance go to zero.

We check the interval for $W_k$.

1. Every ordinary spectral point is at least the asymptotic subrank, which equals $c_k$ for $W_k$ over $\mathbb Q$ [CGZ, p. 3]. For the other endpoint, set $B(t)=(e_0+t e_1)^{\otimes k}-e_0^{\otimes k}$. The coefficient of $t^n$ in $B(t)^{\otimes n}$ is $W_k^{\otimes n}$. Interpolation at $kn+1$ rational points bounds its rank by $(kn+1)2^n$. Thus every ordinary value is at most $2$.
2. For uniform singleton weights the upper quantum functional is at most $c_k$. Indeed we may use the individual singleton shores even for leg $k$ by [VZ, Lemma 6.7]. In a present component there are word weights $t_i$ with $\sum_i t_i=n$. This follows by decomposing into Hamming-weight subspaces, which the projections preserve. On binary words of weight $t_i$ an occurring partition has the form $(n-j_i,j_i)$ with $j_i\le\min(t_i,n-t_i)$. One elementary proof uses column antisymmetrization in a Young symmetrizer. A column of length three vanishes, and each height-two column needs both symbols. If the indicated type were present some Young symmetrizer of that shape would act nontrivially. Thus $\sum_i j_i\le n$ and

$$
                  \frac1k\sum_i h_2(j_i/n)\le h_2(1/k)
$$

by concavity and monotonicity on $[0,1/2]$. The opposite inequality follows from part 1.
3. The point mass on the first singleton gives the first cut rank, equal to $2$ [VZ, Thm. 6.8]. Move linearly from uniform weights to that point mass. The log functional is a supremum of linear forms of the weights with bounded coefficients (here in $[0,1]$), hence continuous. Theorem B supplies the copy bound throughout this path. The intermediate value theorem finishes the proof of Theorem C. $\square$

The criterion is effective as a one-variable sign test. The lower endpoint is the positive root of $(k-1)^{k-1}x^k-k^k=0$. The ratio has no poles on the interval, and its extrema are obtained at endpoints and real roots of $p'q-pq'$ unless it is constant.

### 5.1. A pair invisible to every flattening rank and both endpoints

Take

$$
             X=39W_k,\qquad Y=10W_k^{\otimes 2}\oplus\langle38\rangle ,
$$

where a coefficient denotes a direct sum of copies. Every nontrivial cut of $W_k$ has rank two. Consequently both tensors have rank **78 at every cut**. Their polynomial difference is

$$
                      q(x)-p(x)=(10x-19)(x-2).
$$

Since $c_k\le c_3<19/10$ (cube both sides), $p\le q$ at both endpoints. But at $x=39/20$ the ratio is $3042/3041>1$. This certifies the failure of the modular comparison with no numerical optimization. The ratio increases up to $x=\sqrt{19/5}$ and then decreases, giving

$$
             e_{\rm ex}(X,Y)=e_{\rm M}(X,Y)
                          =\tfrac12\log_2(1521/1520)>0.              \tag{10}
$$

In the reverse direction $q(c_k)>p(c_k)$, so the two tensors are incomparable even in the modular order. The endpoint tests in the forward direction are necessary tests only. No claim that they compute the subrank of an arbitrary tensor is used.


**Equal asymptotic rank and subrank in both directions.** There is a stronger version of the example. Put $A=(k-1)^{k-1}$, $B=k^k$, $p=39x$, $q=10x^2+38$, and

$$
          P=A x^k p+Bq,\qquad Q=A x^k q+Bp .
$$

These are again polynomials with nonnegative integer coefficients. The identity

$$
          Q-P=(A x^k-B)(10x-19)(x-2)
$$

shows that the endpoint values are **equal**. For any nonzero polynomial $f$ in our semiring, the asymptotic subrank of $f(W_k)$ is $f(c_k)$ and the asymptotic rank is $f(2)$. Indeed ordinary spectral duality gives the two extrema, and the polynomials are nondecreasing. Alternatively the lower bound on subrank follows by powering a fixed direct sum of blocks with separately extracted diagonals, and the upper rank bound follows from the interpolation for $W_k$. The endpoint spectral points give the opposite bounds. At every cut the ordinary rank is also $f(2)$.

Nevertheless $P(W_k)$ and $Q(W_k)$ are incomparable for both orders. At $x=189/100$ one has $Q>P$ and at $x=39/20$ one has $P>Q$. Both are valid tests for all $k\ge3$ because $(189/100)^3>27/4$. For $k=3$ all the cut ranks of both tensors are $4602$. For $k=4$ they are $53664$. In the four-leg example $x=9/5$ and $x=39/20$ give $Q-P=5.48704$ and $Q-P=-3.35982921875$ respectively, exactly.

More generally no fixed finite list of ordinary spectral points suffices to test modular comparison on this subsemiring. Given the finitely many values at $W_k$, take rationals $c_k<a<b<2$ avoiding them throughout $[a,b]$. Clear denominators in $(x-a)(x-b)$ and split into positive and negative coefficients $q-p$. All listed tests say $p\le q$, while every $x\in(a,b)$ rules it out by Theorem C. This is the polynomial separation argument used in ordinary spectral theory [VZ], now with modular witnesses.


### 5.2. A positive comparison requiring the interval

For instance $p(x)=38x$ and $q(x)=10x^2+37$ satisfy

$$
                       q(x)-p(x)=10(x-19/10)^2+9/10>0.
$$

Hence both comparisons in the forward direction hold. In contrast the test $p(x)=19$, $q(x)=10x$ fails for all $k\ge3$ despite passing at $2$. For $p(x)=17$, $q(x)=10x$ it passes for $k=3,4$ and fails for $k\ge5$ by direct comparison with $c_k$.


### 5.3. Arbitrary targets against a small-rank supply

Write $D_A(2)$ for a binary diagonal on $A$, with pure factors elsewhere, and similarly $W_A$. A site is active if its singleton rank exceeds one. With two active sites the W tensor and a binary diagonal are equivalent.

**Theorem D.** Suppose every singleton and every nontrivial two-site flattening rank of a nonzero rational $Y$ is at most two. Then $X\preceq_{\rm M}Y$ is equivalent to $X\lesssim Y$ for **every** rational $X$ of the same order. Here is the test for nonzero $X$.

1. Require each flattening rank of $X$ to be at most the corresponding rank of $Y$. A pure target always passes.
2. After the rank test both non-pure tensors are, over an algebraic closure on their active sites, diagonal or W tensors. The only further rejection is a diagonal target on at least three active sites against a W supply.

This extends the supply direction in [G, Thm. 1] to any order. The two-site hypothesis matters beyond order three. It is not a bound just on the local dimensions.

*Classification for the test.* Work over $\overline{\mathbb Q}$, compress each leg to its support and drop rank-one singleton factors. There cannot be just one active site. Two active sites give an ordinary rank-two matrix. Suppose $m\ge3$ remain, all of dimension two. The first two versus the rest cannot have rank one. Otherwise they factor off as an entangled pair. A single remaining site could not be active, and any active site $r$ in a larger remaining factor gives rank four across $\{1,r\}$.

Thus the first two legs have a two-dimensional matrix support. Its determinant pencil is not identically zero. Otherwise its two rank-one basis matrices would share a row or column line, contradicting activity. The binary quadratic determinant therefore has two roots counted with multiplicity on the projective line.

For distinct roots their rank-one matrices have independent column and row pairs. After local changes the tensor is $e_{00}\otimes U+e_{11}\otimes V$. At every $\{1,r\}$ for $r>2$ the rank is the sum of the two $r$-ranks of $U,V$. Both are positive and their sum is at most two. Hence $U,V$ are pure, with independent factors at every remaining site by activity. This is the diagonal case.

For a double root choose its rank-one matrix as $e_{00}$. The independent invertible matrix has lower right entry zero by the double-root condition. Eliminate its upper left entry and rescale to obtain

$$
                 e_{00}\otimes U+(e_{01}+e_{10})\otimes V .
$$

The $\{1,r\}$ flattening is $\left(\begin{smallmatrix}U_r&V_r\\V_r&0\end{smallmatrix}\right)$ with subscripts denoting $r$-flattenings. Its rank is at least twice $\operatorname{rank} V_r$ by independent columns from the two blocks. Thus $V$ is pure. Set $V=e_0^{\otimes(m-2)}$. Any entry of $U_r$ outside the row and column of the sole nonzero entry of $V_r$ must vanish, by the corresponding three-by-three minor. Varying $r$ leaves $U$ supported on words of weight at most one. All weight-one coefficients are nonzero by activity. Remove the constant coefficient by a shear on the first leg and rescale. This gives $W_{[m]}$.

*Proof of the comparison.* By [A, Prop. 3.1] passing to a field extension preserves the possible joint ordinary spectral evaluations on the original tensors. Thus ordinary asymptotic comparisons descend to $\mathbb Q$ by duality, including the case of nonsplit pencils. No descent of modular maps is needed.

The rank test is necessary by [A, Lemma 5.2] or Theorem B at a single cut. In particular the active target set $A$ is contained in the active supply set $C$. A diagonal supply restricts to a diagonal on any subset by contracting extra legs, and a binary diagonal degenerates to $W_A$ by the interpolation in §5. A W supply restricts to $W_A$ by evaluating extra active legs at $e_0^*$. This covers the two-site diagonal too. All these ordinary comparisons imply modular ones. For the remaining case take singleton weights uniform on $A$ and zero elsewhere. Their value on $D_A(2)$ is $2$, since additional pure legs do not affect those projections. On $W_C$ the value is at most $2^{h_2(1/|A|)}<2$ by the binary word calculation of §5, using $\sum_{i\in A}j_i\le n$. These values are invariant under equivalence over the algebraic closure by evaluating the quantum functional over $\mathbb C$. Theorem B excludes the modular comparison. $\square$

**A smaller set of rank tests on the supply.** Theorem D remains true if one only requires singleton ranks at most two and, for some active site $i$, all pair ranks involving $i$ at most two. The case of no active site is immediate. To see this choose $i$ as the first active leg. Every pair used in the classification has the form $\{1,r\}$. In particular the exclusion of a factored-off entangled pair only uses such a cut. The classification then shows that all the other ranks of the supply are at most two as well. Use the original rank test on the target, whose active set may omit $i$.

**Finite audit.** The script pencils.py enumerates all $65535$ nonzero arrays in $\{0,1\}^{2\times2\times2\times2}$, with matrix ranks computed over $\mathbb Q$. Exactly $3207$ meet the pair-rank requirement. Of those, $81$ have no active site, $324$ have two, $480+96$ are W on three or four active sites, and $1608+618$ are diagonal over the algebraic closure on three or four active sites. The audit compares determinant types at all active pairs, including $144$ arrays with nonsplit pencils. This tests the classification over small inputs. In this four-leg format every pair cut has a shore containing a given site, so it does not independently test the savings in the preceding paragraph for five or more sites.

For a separate five-site test, star.py exhausts all binary arrays satisfying the rank conditions at a fixed center. First enumerate nonzero $4$-by-$8$ binary flattenings of rational rank at most two. Rank one contributes $15\cdot255$ matrices. Rank two determines its column plane uniquely. The pairs of distinct nonzero binary columns span $55$ planes. A plane containing $b$ binary columns, zero included, contributes $b^8-1-(b-1)255$ matrices. This gives $1804575$ arrays before the other three center cuts are tested. Of the arrays passing all four cuts, $22426$ have active center and all pass the six remaining cuts. Among $196605$ with inactive center, $186984$ fail at least one remaining cut. For example a pure center and two disjoint binary wires on the four other sites pass the center cuts but a cut separating both wires has rank four. Thus the active-center assumption in the smaller test matters.


**Corollary E (W targets against general supplies).** For any nonzero rational $Y$ and any $A$ of size at least two,

$$
 W_A\preceq_{\rm M}Y\quad\Longleftrightarrow\quad W_A\lesssim Y
 \quad\Longleftrightarrow\quad
 \operatorname{rank}_{S|S^c}(Y)\ge2\ \text{for every cut splitting }A .
$$

Indeed the condition is necessary. Over the algebraic closure split $Y$ repeatedly at rank-one cuts into a product on disjoint sets of legs until every nontrivial factor has no rank-one cut. All of $A$ must belong to one factor. By [CGZ, Thm. 1.9] that factor degenerates to the W tensor on its legs. Contract the other factors to scalars and restrict the W tensor to $A$. Degeneration implies ordinary asymptotic restriction and scalar extension descends as above. This corollary follows from the cited rank and degeneration results even without Theorem A. It clarifies the asymmetry of Theorem D. An arbitrary supply against a diagonal target of three or more active sites in a larger system remains outside this proof.


## 6. Scope

Theorem A makes no assertion about crossing cuts. For example $12|34$ and $13|24$ need not give commuting projections. Lemma 1 uses a tree of spaces, and Lemma 2 uses the fact that an operator on the current shore does not straddle any later cut. Theorem C gives equality of the two orders on the stated subsemiring, with no claim that its elements exhaust the tensors of border rank two or the rational tensor semiring. It leaves the general comparison and the square problem of [E, Problem 7.13] open. Known prior cases include [G, Thms. 1–2]. The new ingredients proposed here are the arithmetic transfer on a laminar family, the invariant-sum obstruction and their combination with [VZ]. The ordinary spectral theorem and the value of the W asymptotic subrank are external inputs.


### 6.1. Two algebraic alternatives used in the machine checks

The supporting Lean 4 files check the following alternative arguments. They also avoid any need for numerical linear algebra.

**Collision codimension.** Instead of one large fiber in Lemma 1, let $W$ be spanned by all differences of row subset sums having equal colors, where the color is the list of pairings. If $W$ has codimension $t$ inside the row span, choose $t$ original rows whose images form a basis modulo $W$. All their $2^t$ subset sums must have different colors, since a collision would be a nontrivial linear dependence in the quotient. Thus $2^t\le 2^{br_S}$. Each generator still has coefficients in $\{-1,0,1\}$. A basis can be chosen among the generators. This is the content of the dimension estimate in Cube.lean.

**Halving without orthogonal projections.** Over any field, let a finite group $G$ act on a vector space of finite dimension, every nonzero invariant subspace having dimension at least $2\dim U$. Define

$$
                   s(I)=\sum_{g\in G} (2\dim(I\cap gU)-\dim I).
$$

The function is invariant and satisfies $s(I)+s(J)\le s(I+J)+s(I\cap J)$ by the dimension formula and $(I\cap W)+(J\cap W)\subseteq(I+J)\cap W$. Its values are bounded integers. Choose a maximizer of largest dimension. The sum of this maximizer with any of its translates is again a maximizer, hence the original maximizer is invariant. Its score is nonpositive by the dimension assumption, including when it is zero. Consequently every $I$ has a translate $gU$ with $2\dim(I\cap gU)\le\dim I$. This proves the needed halving statement. For recovery, use the quotient maps onto $V_S/gU$ and a left inverse of their stack. These arguments are checked in Halving.lean and Recovery.lean.

Peeling.lean checks the induction and the simultaneous-threshold deduction with explicit hypotheses on the block actions and the arithmetic decomposition. Arithmetic.lean checks the scalar cancellation and the finite row bounds. Gap.lean checks the exact witness and its extremum. The checks do not formalize the realization of all tensor spaces and Schur projectors, the tree assembly, the cited spectral theorems or the complete asymptotic argument.


## References

- [A] OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L912-L995), §5.1, in particular Definition 5.1.
- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), arXiv:2612.39031v1, Theorem 2.10, Proposition 4.12 and Question 4.13. In earlier versions the latter was numbered 4.7.
- [G] David Gehring, [Two cases of Eto's Question 4.7](https://hexagonmath.org/pdf/2612.06053), Theorems 1–2 and Lemma 3.
- [VZ] Péter Vrana and Jeroen Zuiddam, [The asymptotic spectrum of tensors is connected](https://arxiv.org/pdf/2611.34664#page=49), §§5–6, especially 6.7–6.11.
- [CVZ] Matthias Christandl, Péter Vrana and Jeroen Zuiddam, [Universal points in the asymptotic spectrum of tensors](https://arxiv.org/abs/1709.07851). Background on the singleton quantum functionals.
- [CGZ] Matthias Christandl, Fulvio Gesmundo and Jeroen Zuiddam, [A gap in the subrank of tensors](https://arxiv.org/pdf/2212.01668#page=3), §1.2.
