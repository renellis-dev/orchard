# Exact recovery for star targets with arbitrary supply

**Orchard · Research note G · 28 December 2026 (UTC+8)**<br>
A proposed affirmative case of Eto's Question 4.13. The finite conversion uses rational linear algebra, two simultaneous errors and no spectral theorem. All logarithms are binary, except for $\ln$.

## 1. A constant factor at the same power

Use $k=l+1$ sites. At site 1 place a register holding a tuple, and at each of the $l$ remaining sites one of its letters. With $\mathbf d=(d_2,\ldots,d_k)$ and $D=\prod_{i=2}^k d_i$, the target is the star tensor

$$
     X=S(\mathbf d)=
     \sum_{1\le j_i\le d_i}|j_2,\ldots,j_k\rangle_1
                     |j_2\rangle_2\cdots |j_k\rangle_k .
$$

Thus $X$ is a product of independent pairs from a common center. After grouping copies by sites, its $n$-th power is the $N$-by-$N$ identity for $N=D^n$ across site 1 versus the rest. All leaf maps must operate separately. No restriction on the nonzero rational supply $Y$ is imposed. In particular it need not have tight support, low rank, or a prescribed format.

Use the definitions of note A, §1. At power $n\ge1$, $P$ is the sum of $J$ product images of $Y^{\otimes n}$ by dyadic matrices. Their entries have absolute value and reduced denominator at most $2^{Hn}$. Take $Y$ integral by choice of representative. Write $D_Y$ for the product of its leg dimensions, and take $H,g$ nonnegative integers. Set

$$
  a=\lceil\log D\rceil,\qquad B=2kH+g+\lceil\log D_Y\rceil+
                     \lceil\log\max(1,\|Y\|_\infty)\rceil,\qquad t=a+B+3.
$$

**Theorem 1 (finite recovery).** Suppose $J\le2^{gn}$, $c\ge a+1$ an integer, and

$$
                   I_N=P+2^{cn}Z+L,\qquad
               Z\ {\rm integral},\qquad \|L\|_\infty\le2^{-cn}.       \tag{1}
$$

Then at the **same power** $X^{\otimes n}$ is an exact sum of at most

$$
                         2^{l(l+1)/2}t^l J                          \tag{2}
$$

rational product images of $Y^{\otimes n}$. More precisely the new expression is a sum of at most $2^{l(l+1)/2}t^l$ product images of $P$ itself. Each such image postcomposes every one of the $J$ terms by the same tuple of local maps.

The multiplier in (2) does not depend on $n$. The proof does not bound the heights of the new rational maps or claim a polynomial-time construction. It does not require retaining any old local map unchanged.

**Corollary 2.** For every such pair, $e_{\rm M}(X,Y)=e_{\rm ex}(X,Y)$, hence $X\preceq_{\rm M}Y$ if and only if $X\lesssim Y$. The same holds for every nonzero target whose singleton ranks satisfy

$$
                        r_1(X)=\prod_{i=2}^k r_i(X).                \tag{3}
$$

Any site can be used as center.

Indeed, fix one precision $c=a+1$ in the definition of the modular exponent. For any fixed positive slack, both $g$ bounding the copy exponent and the prescribed height rate $H$ can be taken fixed at all sufficiently large powers. The factor in (2) has vanishing log rate. The other implication follows by rounding fixed exact blocks as in note A, §5. For (3) first compress all sites to their supports over $\mathbb Q$. This is a rational local equivalence with unused coordinates removed. The first flattening is then square and invertible. Its inverse is a map on the center alone. This yields the star. Such fixed rational equivalences cost zero asymptotic exponent in both directions by the same fixed-block rounding and composition, or by taking a star representative of the rational class. The explicit constant in Theorem 1 is for the displayed identity representative.

## 2. Two finite lemmas

**Lemma 3 (arithmetic rank).** In (1) one has $\operatorname{rank}_{\mathbb Q}P\ge N/t$.

*Proof.* All denominators clear in $Q=2^{kHn}P$ because the entries are dyadic, and $Q$ has absolute entries at most $2^{Bn}$. This follows by multiplying the $k$ matrix entries and the input coefficient and summing at most $JD_Y^n$ terms. Choose $r=\operatorname{rank}P$ independent columns of $Q$ spanning its column space.

Pair the $2^{nN}$ integer rows in $\{0,\ldots,2^n-1\}^N$ with these columns. Equal pairings for two distinct rows would give a nonzero integer difference $w$ with $wP=0$ and $\|w\|_\infty<2^n$. Then

$$
                  w-2^{cn}wZ=wL,\qquad
            \|wL\|_\infty< N 2^n 2^{-cn}\le1 .
$$

The left side is integral, so it vanishes. But every coordinate of $w$ is smaller in absolute value than $2^{cn}$. This is impossible for a nonzero multiple of $2^{cn}$. Hence the pairing map is injective.

The absolute value of any pairing is at most $2^{(a+1+B)n}$. There are at most $2^{tn}$ possible integers per column. Therefore $2^{nN}\le2^{tnr}$, proving the claim. $\square$

Using a box of side $2^n$ instead of a binary cube keeps the rank fraction constant at fixed height rate. There is no comparison of $H$ with $c$. The use of small integer rows is related to the argument in [G, §3] and to note A, Lemma 1.

**Lemma 4 (product images).** Let $V=\bigotimes_{i=1}^l V_i$ over an infinite field, with each dimension positive and finite. If a subspace $U$ has dimension at least $\dim V/t$ for a positive integer $t$, then at most

$$
                   K_l(t)=2^{l(l+1)/2}t^l
$$

images of $U$ by products of endomorphisms of the $V_i$ span $V$.

*Proof.* Use induction starting with $l=0$, where the assertion is immediate. Write $V=V_1\otimes W$, let $m=\dim V_1$ and $b=\dim W$, and choose a basis $e_1,\ldots,e_m$ of $V_1$. In $U$ take the subspace with blocks $1,\ldots,i-1$ zero, and project it to block $i$. Call the resulting subspace $U_i\subseteq W$. The kernel is the next subspace of the filtration, so

$$
                      \sum_{i=1}^m\dim U_i=\dim U .
$$

Call $i$ good if $\dim U_i\ge b/(2t)$. There are at least $m/(2t)$ good indices since the sum is at most the number of good indices times $b$ plus $mb/(2t)$.

By induction there are $K_{l-1}(2t)$ products on $W$ whose images of $U_i$ span $W$ for each fixed good $i$. Pad with zero maps if necessary, or repeat a map. The **same** products can be chosen for all good indices. In the entries of the local maps each spanning requirement has a maximal minor which is a nonzero polynomial, by the fixed-index assertion. The product of these finitely many minors is nonzero and has a nonvanishing specialization over an infinite field. When $W$ is the ground field there are no parameters to choose.

Apply these products on $W$ and project the first factor onto its good coordinates. Their combined images span the whole good-coordinate subspace tensored with $W$. Indeed for each good $i$ the vectors coming from the $i$-th filtration step are zero in all earlier blocks and span the $i$-th block on projection. Choosing $b$ of them per good index gives a block triangular basis. Finally at most $2t$ maps from the good coordinates into $V_1$ have images spanning $V_1$, by dividing its basis into batches. Compose these maps with the first projection. The number needed is at most $2tK_{l-1}(2t)=K_l(t)$. $\square$

*Proof of Theorem 1.* Apply Lemma 4 to the row space of $P$ on the leaves, using Lemma 3. In matrix notation the products act by right multiplication by $G_h$ (transpose conventions are immaterial as transposes of products are products). The vertical stack of $PG_h$ has full column rank. A rational left inverse, partitioned into blocks $A_h$, gives

$$
                         \sum_h A_h P G_h=I_N .
$$

Each $A_h$ is a permitted center map and each $G_h$ acts separately on every leaf. Expanding $P$ proves (2). $\square$

### 2.1. A second recovery theorem, formalized at linear overhead

**Theorem 1a.** Under the hypotheses of Theorem 1, at most $(an+1)tJ$ product images suffice. In this version the postcompositions on the leaves can all be taken to be products of local signed permutations. Only the center needs general rational linear maps.

Here is the proof used in the formalization. It is useful when the alphabet sizes or the height bound make the constant in (2) large. Put $Q=2^{kHn}P$ and let $U=\ker Q$ on the leaf coordinate space $V$ of dimension $N$. Lemma 3 gives $N\le t(N-\dim U)$. The finite group $G$ of products of local signed permutations acts irreducibly on $V$ over $\mathbb Q$. In fact one can isolate any chosen nonzero coordinate of a vector by repeatedly adding its image under a sign change fixing that coordinate and negating another specified coordinate. A leaf on which the two words differ suffices. No zero coordinate is reintroduced. The coordinate axes are permuted transitively.

For a subspace $I$ consider the integer score

$$
              \sum_{g\in G}\big[t\dim(I\cap gU)-(t-1)\dim I\big].
$$

This is invariant and supermodular under sums and intersections, by the dimension formula, as in note A, §6.1. A maximizer of largest dimension is invariant because summing it with a translate gives another maximizer. Hence it is zero or $V$. At either the score is nonpositive, by the rank bound. Thus for each $I$ some $g$ has

$$
                   t\dim(I\cap gU)\le (t-1)\dim I .
$$

Successively intersecting with such translates halves the current dimension in at most $t$ steps. Indeed each decrease is at least $1/t$ of the final dimension of that batch. After $an+1$ batches the intersection is zero since $N\le2^{an}$. Stack the maps $Qg^{-1}$ for the chosen elements. The stack has trivial kernel and admits a rational left inverse. Expanding the resulting identity gives the claim, absorbing the common scalar at the center. $\square$

**Precise Lean statement.** In StarTensor.lean the declaration

$$
              \texttt{Orchard.Cover.exponential\_recovery}
$$

allows an arbitrary finite list of integral nonzero or zero input terms. A list index $z$ specifies the coefficient, center letter and one local letter per leaf. For $Y^{\otimes n}$ take the full list of $(D_Y)^n$ entries with their actual letters. Put $f=\lceil\log D_Y\rceil$, $m=\lceil\log\max(1,\|Y\|_\infty)\rceil$, $h=H$. The list has length at most $2^{fn}$ and coefficients at most $2^{mn}$ in absolute value. Scale each dyadic matrix separately by $2^{hn}$, giving integral entries bounded by $2^{2hn}$. This is the input convention of the Lean theorem. Its identity hypothesis divides the resulting product images by $2^{khn}$ and includes both errors of (1). Its conclusion is an entrywise equality with a sum indexed by a set of size at most $(an+1)(a+2kh+g+f+m+3)$ times the original index set of $J$ copies. The returned leaf maps are rational and each takes only its own input letter.

Rate.lean uses the list at power one, with $n$-tuples of indices and product coefficients. RatInput.lean allows rational coefficients. If $d$ clears them, the image has common denominator $d^n2^{khn}$. The proof of the hard direction fixes $a=D$, $c=a+1$ and absorbs the linear loss into half the slack.

Blocks.lean and Round.lean prove the converse. For fixed slack use exact blocks of lengths $N$ through $2N$, clearing denominators for each length. Concatenation gives a uniform linear bit bound at every larger length. Only a single scalar at the center needs rounding. In the namespace Orchard.Cover the final statements

$$
\texttt{rational\_star\_rate\_iff},\qquad \texttt{rational\_star\_preorder\_iff}
$$

identify all feasible exponents and in particular the two orders for the displayed star. Bound (2), changes of target and spectral evaluations are separate manuscript arguments.

## 3. Exact copy costs in arbitrary order

For the supply $Y^{\otimes n}$ apply arbitrary rational maps from each leaf into its target dimension $d_i^n$, leaving site 1 unchanged. Let $R_n$ be the maximum possible rank of the first flattening afterwards. It is the generic rank over the rational function field of the matrix entries, since a nonzero polynomial over $\mathbb Q$ has a nonvanishing rational specialization. Write $J_n$ for the fewest copies in an exact conversion at power $n$. Then

$$
             \frac{D^n}{R_n}\ \le\ J_n\
                 \le\ \left\lceil(1+n\ln D)\frac{D^n}{R_n}\right\rceil .          \tag{4}
$$

In particular

$$
        e_{\rm M}(X,Y)=e_{\rm ex}(X,Y)
                         =\log D-\sup_{n\ge1}\frac{\log R_n}{n}.                 \tag{5}
$$

The expression (5) uses a regularization. It is not a finite stopping rule at the boundary of a comparison.

*Proof.* Each summand has rank at most $R_n$. For the upper bound we need a cover linear in $D^n/R_n$ up to a logarithm, instead of the fixed-density estimate in Lemma 4. Let $U$ be the row space realizing rank $r=R_n$ on the $N=D^n$ leaf coordinates. After scalar extension to $\mathbb R$ take the orthogonal projector onto $U$. Averaging its conjugates by products of signed permutations on the individual leaves gives $(r/N)I$. Indeed the independent signs kill every off-diagonal entry, and the permutations act transitively on the coordinates.

If the span already obtained is $B$ of dimension $b$, the average dimension of its intersection with a translate of $U$ is at most $br/N$. This follows by bounding that dimension by the trace of the product of the two orthogonal projectors. Thus some translate reduces the codimension of $B$ by a factor at most $1-r/N$. Starting from zero and taking the ceiling in (4) leaves codimension less than one by $1-x\le\exp(-x)$. The translates are rational, so the same full rank holds over $\mathbb Q$. Stacking and taking a left inverse at site 1 proves the upper bound. Since $1\le R_n\le D^n$ and $R_{n+m}\ge R_nR_m$ by tensoring maps, Fekete's lemma and Corollary 2 give (5). $\square$

### 3.1. A bound for arbitrary targets

There is also a consequence for any nonzero rational target $T$, with no equality assumption on the ranks $r_i=r_i(T)$. For every nonzero supply $Y$,

$$
       0\le e_{\rm ex}(T,Y)-e_{\rm M}(T,Y)
           \le\min_i\log\left(\frac{\prod_{j\ne i}r_j}{r_i}\right).                \tag{5a}
$$

Thus a strict separation, if one exists, is bounded by the logarithmic defect from (3). This bound need not be sharp. Unlike (5), its right side requires only finite matrix ranks.

To prove (5a) choose $i=1$ and let $S$ be the star with leaf sizes $r_2,\ldots,r_k$. Then $T$ is an exact restriction of $S$, since an arbitrary list of coefficient vectors can be installed by a center map. For the reverse conversion from $T$ to $S$, the number $R_n$ of §3 is precisely $r_1^n$. Maps on all leaves into their support dimensions lose no rank, and none can increase it. Thus

$$
  e_{\rm ex}(T,Y)\ \le\ e_{\rm ex}(S,Y)=e_{\rm M}(S,Y)
       \ \le\ e_{\rm ex}(S,T)+e_{\rm M}(T,Y)
       =\log(D/r_1)+e_{\rm M}(T,Y).
$$

For clarity the composition inequality follows by first choosing the outer conversion at a desired precision, with fixed height and copy rates. Choose the inner precision afterwards. The outer product maps send a bounded error to an error amplified by at most $2^{Cn}$, summing all entries and copies, and lose at most $Cn$ powers of two from an integral divisible error, for a constant $C$ fixed by the outer bounds. Take an extra bit of precision per copy in both approximations to absorb addition. The composed maps are dyadic with linear height exponent and the copy counts multiply. Exact outer conversions may first be rounded at the required rate as in note A. This proves the inequality by decreasing the slack and also justifies the zero-cost change of representatives in Corollary 2. Permuting sites gives (5a).


## 4. A finite-dimensional formula for three sites

Here is a convenient spectral evaluation of (5). The **ordinary** part in this section is a consequence of Alman, Li and Pratt [ALP, Cor. 8.9 and Prop. 8.13]. We include the deduction, so that the genuinely arithmetic assertion, the transfer of the same answer to the modular order, is separate.

For three sites write $X=\mathrm{EPR}_{12}(d)\otimes\mathrm{EPR}_{13}(e)$. Let $\zeta^\theta$ denote Strassen's upper support functional, the exponential of the minimum over bases of the maximum weighted marginal entropy on the support. Write

$$
 Z_{12}(u)=\zeta^{(u,1-u,0)}(Y),\qquad
 Z_{13}(u)=\zeta^{(u,0,1-u)}(Y).
$$

The edge functionals are spectral by [ALP, Cor. 8.7]. Each can be evaluated from the corresponding Harder--Narasimhan dimension data as a sum $\sum_j n_j^u m_j^{1-u}$ by [ALP, Cor. 8.8], on compressing to the leg supports.

**Corollary 5.** Both copy exponents are

$$
       \max\left\{0,\ \max_{0\le u\le1}\log\frac{de^u}{Z_{12}(u)},
                       \ \max_{0\le u\le1}\log\frac{d^u e}{Z_{13}(u)}\right\}.    \tag{6}
$$

*Proof.* The ordinary exponent is the positive part of the largest log ratio over ordinary spectral points. This is Strassen duality applied with rational approximations to the exponent as in note A, §5. Each maximum in (6) gives a lower bound using the corresponding edge. In the other direction let $\phi$ be any ordinary point and set

$$
 s=\log\phi(\mathrm{EPR}_{12}(2)),\quad
 t=\log\phi(\mathrm{EPR}_{13}(2)),\quad
 v=\log\phi(\mathrm{EPR}_{23}(2)).
$$

Each is in $[0,1]$ and $s+t+v\ge2$ [ALP, §8]. A pair of size $b$ has value $b$ to its respective exponent by the usual comparison with powers of two.

Suppose $s\ge t$. Then $s>0$, and putting $u=t/s$ gives $s(1-u)=s-t\le v$. On any tensor made of three pairs, one for each edge (a rectangular matrix multiplication tensor), $\phi$ therefore dominates the $s$-th power of the edge point with weights $(u,1-u,0)$. The three exponents of this power on pairs $12,13,23$ are $s,t,s-t$. By [ALP, Cor. 8.9], the value of this edge point on $Y$ is the supremum over matrix multiplication tensors obtained by restriction from powers of $Y$, with the appropriate roots. Consequently $\phi(Y)\ge Z_{12}(u)^s$. Hence

$$
               \log\frac{\phi(X)}{\phi(Y)}
                    \le s\log\frac{de^u}{Z_{12}(u)} ,
$$

which is bounded by the positive part in (6). The case $t\ge s$ follows on exchanging sites 2 and 3. This proves (6) for the ordinary cost. Theorem 1 and Corollary 2 give exactly the same cost in the modular setting. $\square$

### 4.1. An example invisible to all cut ranks

Take $Y=|0,1,0\rangle+\sum_{j=1}^7 |j,0,j\rangle$. Its three singleton ranks are $(8,2,8)$. For $X$ with $(d,e)=(2,4)$ the ranks are $(8,2,4)$, so every cut passes. Yet the extra copy exponent is strictly positive. Indeed $Y$ is a direct sum of a unit and a pair of size seven on 1 and 3, whence

$$
            \frac{\phi(X)}{\phi(Y)}=\frac{2^{s+2t}}{1+7^t}.
$$

At every $t\in[0,1]$ the value $s=1$ is realized on the edge $(t,1-t,0)$. Thus the optimizing $t$ is the unique interior point where $7^t/(1+7^t)=2/\log 7$. Writing $h$ for binary entropy gives

$$
   e_{\rm ex}=e_{\rm M}=1-h\left(1-\frac{2}{\log 7}\right),
   \qquad 0.13441801614< e_{\rm M}<0.13441801615 .                   \tag{7}
$$

For instance the derivative of $1+2t-\log(1+7^t)$ decreases from a positive value to a negative one. The entropy identity follows by the two-point entropy variational formula or by substitution. For comparison $(d,e)=(2,2)$ costs exponent zero, since $\log(1+7^t)\ge1+(t/2)\log 7\ge1+t$.

### 4.2. Mechanical checks of the finite argument

The file Stars.lean proves the fraction bound of Lemma 3 for the identity equation, with $Q$ already cleared of denominators and its stated pointwise height bound supplied. The final declaration is Orchard.identity_fraction. The dimension used there is the span dimension of the rational columns of $Q$. The common products in Lemma 4 use polynomial nonvanishing in the manuscript. The formal proof of the asymptotic implication instead uses Theorem 1a.

For the recovery test, permute the coordinates, split them into blocks of size $b$, and take the following rank-one matrix on each block, with $q=2^c$ and $0\le i,j<b$,

$$
                P_{ij}=q^{-i}\left(q^j+q^{-1}{\bf1}_{j=b-1}\right).
$$

Set other blocks to zero. The strictly upper entries coming from $q^{j-i}$ are divisible by $q$, the strictly lower ones are at most $1/q$, and the extra column term is at most $1/q$ even where a large term also occurs. In the test $n=1$ and $P$ is a dyadic center image of the identity target. The script recovery.py executes the filtration proof of Lemma 4 and computes the final rational left inverse. With four binary leaves and $b=4$ it uses eight product images to obtain the $16$-by-$16$ identity from a matrix of rank four for each of four chosen permutations. This is a test of repairing a particular image. The original target can of course produce itself without recovery.



## 5. The sharp price of relying on cut ranks in three parties

Positive local ranks by themselves give a necessary test. How much can one lose if **every** cut passes that test? We answer this for a fixed three-party star, maximizing over all nonzero rational supplies of arbitrary formats. The upper bound uses (6). The optimizing supplies, including their finite costs, can be checked by separate linear algebra.

**Theorem 6.** Let $X$ have dimensions $(de,d,e)$ as in §4. Suppose $d\ge e\ge2$, putting the larger leaf first by relabeling. Put $N=de$, $a=N-1$, $b=d-1$ and

$$
       p=\frac{\log(be)}{\log(ab)}.
$$

Among all rational $Y$ satisfying $r_i(Y)\ge r_i(X)$ for $i=1,2,3$, the largest extra copy exponent, in either order, is

$$
 \boxed{\ \log d-h(p)-(1-p)\log b\ }\ >0 .                          \tag{8}
$$

It is attained at the direct sum

$$
             Y_{d,e}=\mathrm{EPR}_{13}(a)\ \oplus\
                         \mathrm{EPR}_{23}(b).                     \tag{9}
$$

For equal leaves tending to infinity, the worst exponent divided by $\log d$ tends to $2/3$. In particular the loss is unbounded. The result concerns the **common** exponent in Corollary 2. It is not a gap between modular and exact conversion.

*Proof.* We give a uniform lower bound for $Z_{12}(u)$. Compress to the supports and put $n=r_1(Y)$, $m=r_2(Y)$. In any product basis, connect the first two indices if their pair occurs at some third index. There are no isolated vertices, since each singleton flattening is concise. Choose an inclusion-minimal edge cover. Each selected edge has an endpoint of degree one in that cover, since otherwise the edge can be removed. Thus its components are disjoint stars including single edges. Let their two side sizes be $(n_j,m_j)$, $1\le j\le s$. Each component is a full rectangle with one singleton side. We have $\sum n_j=n$, $\sum m_j=m$ and $2\le s\le\min(n,m)$, since both $n,m$ are at least two.

On these rectangles choose a component with probabilities proportional to $n_j^u m_j^{1-u}$, then the uniform edge in the component and one witnessing third index per edge. The first two marginals both determine the component. The weighted entropy is $\log\sum_j n_j^u m_j^{1-u}$. This holds in every basis. Therefore

$$
 \begin{split}
 Z_{12}(u)&\ge\sum_j n_j^u m_j^{1-u}\\
          &\ge(n-s+1)^u+(m-s+1)^{1-u}+s-2\\
          &\ge(n-1)^u+(m-1)^{1-u}\ge a^u+b^{1-u}.                   \tag{10}
 \end{split}
$$

For the second line use $xy\ge x+y-1$ for $x,y\ge1$ and concavity of each power, putting all excess over one on one part to minimize the sum. For the third line the increases from $n-s+1$ to $n-1$ and from $m-s+1$ to $m-1$ are at most $(s-1)^u-1$ and $(s-1)^{1-u}-1$ respectively, by decreasing increments. Their sum is at most $s-2$ since $v^u+v^{1-u}\le v+1$ for $v\ge1$.

The other orientation uses the same bound with $e$ in place of $d$ in $b$. For fixed $N$ and $u$, the function

$$
              x\longmapsto\frac{N^u x^{1-u}}
                             {(N-1)^u+(x-1)^{1-u}}
$$

is nondecreasing for $x\ge2$, since the sign of its derivative is given by the nonnegative product $(1-u)((N-1)^u-(x-1)^{-u})$. Thus the larger leaf gives the larger limiting ratio in (6). The supply (9) has singleton ranks $(N,d,N+d-2)$, and equality $Z_{12}(u)=a^u+b^{1-u}$ follows by additivity on these two blocks.

It remains to maximize $\log d+u\log e-\log(a^u+b^{1-u})$. It vanishes at both endpoints and is strictly concave since $ab>1$. The unique maximizing $u$ satisfies $a^u/(a^u+b^{1-u})=p$. Substitution gives (8). For $d=e\to\infty$, $p\to2/3$ and $h(p)$ stays bounded. $\square$

### 5.1. Finite copy counts without the spectral formula

For this part allow either order of $d,e\ge2$. Set $a=de-1$, $b=d-1$, and take the supply (9) with these parameters. For every integer $n\ge1$,

$$
 \begin{split}
 L_n&=\sum_{h=0}^n\binom nh\min\{a^h,b^{n-h}e^n\},\\
 R_n&=L_n,\qquad J_n=\left\lceil (de)^n/L_n\right\rceil .            \tag{11}
 \end{split}
$$

These are ordinary ranks and exact rational copy counts. No finite-level equality with a modular copy count is claimed.

A block word records which direct summand is used in each position. For a word with $h$ uses of the first summand, put $A=a^h$, $B=b^{n-h}$, $F=d^n$, $G=e^n$. Its tensor at sites $1,2,3$ is

$$
                     \sum_{i=1}^{A}\sum_{l=1}^{B}
                          |i\rangle|l\rangle|i,l\rangle
$$

with the block word readable at each site. After the leaf maps its center rows lie inside a space of dimension at most $BG$, and there are only $A$ rows. Summing gives the upper rank bound $L_n$. Note that $L_n\le FG$ since the sum of $B$ over all words is $d^n$.

To attain $L_n$ allocate disjoint sets of $B$ first-leaf basis vectors to the words. For each word keep $\min(A,BG)$ independent rows from the available rectangle of dimensions $B,G$. This is possible because the map at the third site can send each $(i,l)$ separately to a chosen second-leaf vector or to zero.

To attain the copy count, use $\lceil FG/L_n\rceil$ copies. Pass through their words in any fixed order. Give each word up to $\min(A,BG)$ consecutive slots of a cyclic list of the $G$ second-leaf coordinates, stopping after $FG$ slots in all. Within a given copy and word, each coordinate occurs at most $B$ times. Assign those occurrences distinct indices $l$ from 1 to $B$. Use a different center index $i$ for every slot of the word, and at the third site map $(i,l)$ to the indicated coordinate and all unused pairs to zero.

At the first leaf assign to each triple (copy, word, $l$) a vector $(1,u,\ldots,u^{F-1})$ with distinct rational $u$ across the triples. For a fixed second-leaf coordinate exactly $F$ slots occur, with distinct triples. The corresponding vectors span the whole first leaf by the Vandermonde determinant. Thus the stacked rows span the target. A rational left inverse on the center completes the exact conversion. Conversely $J_n L_n\ge FG$, proving (11).

The exponential rate of $L_n$ is

$$
     \max_{0\le v\le1}
       \{h(v)+\min(v\log a,(1-v)\log b+\log e)\}.
$$

This follows from the binomial estimates and the $n+1$ terms. The branches meet at $p$ in (8). Since the maximizing $u$ above lies strictly between 0 and 1, one has $1/(1+b)<p<a/(1+a)$. The left branch is therefore increasing up to $p$, and the right branch decreasing after it. This proves the exponent directly for these supplies; Corollary 2 transfers it to the modular order.

For $(d,e)=(2,4)$, (9) is equivalent to the example in §4.1. For the same target with the two leaves exchanged, $(4,2)$, (9) instead gives a worse supply. Some exact counts are

$$
 \begin{array}{c|rrrrr|c}
 (d,e)&J_1&J_2&J_3&J_{10}&J_{100}&e_{\rm M}\text{ (approx.)}\\ \hline
 (2,4)&2&3&3&6&64785&0.13441802\\
 (4,2)&3&4&6&42&1303715101884&0.37054657
 \end{array}
$$

The large counts are integer evaluations of (11), not enumerations of transformation matrices. For example, the second row has $L_1=3$, $L_2=19$ and $L_3=102$. If the original supply $a=7,b=1$ is kept while the target is reduced to $d=e=2$, the same slot argument still applies, since it needs $b+1=d$ but does not need $a+1=de$. In this case $4^n/2\le L_n<4^n$ for $n\ge1$: at least half the block words have $h\ge n/2$, and the all-second word contributes only one row. Hence $J_n=2$ at every positive power although the extra copy exponent is zero.

### 5.2. An example with any number of nontrivial leaves

With $m+1$ leaves of size $b_0\ge2$, let $q=b_0^{m+1}-b_0+1$. Use the direct sum of $b_0-1$ units and a label of size $q$ shared by the center and the last $m$ leaves. The first leaf of the large block is trivial. Every cut passes: a nonempty set of leaves containing a last leaf has rank $b_0^{m+1}$, and the first leaf alone has rank $b_0$.

The denominator $L_n$ in the exact count is now

$$
        \sum_{h=0}^n\binom nh(b_0-1)^{n-h}
                         \min(q^h,b_0^{mn}).
$$

The argument for (11) uses $F=b_0^n$, $G=b_0^{mn}$ and one first-leaf vector per word. The other leaves all see the same $q^h$-valued label. To implement a slot, each independently writes its own coordinate of the selected tuple among the $G$ possibilities. No map acts jointly on these leaves. There are $F$ words. Thus the exact copy number is $\lceil FG/L_n\rceil$.

The common exponent is $\log b_0-h(v)-(1-v)\log(b_0-1)$ with $v=m\log b_0/\log q$. Indeed the two type branches meet there, and $1/b_0<v<q/b_0^{m+1}$. The first inequality uses $\log q<(m+1)\log b_0$. The second follows since the distribution with $b_0-1$ masses $1/b_0^{m+1}$ and one mass $q/b_0^{m+1}$ has entropy strictly below $\log b_0$. At $m=2$, $b_0=2$ the finite counts agree with the first row of the table, now on four sites. This family is not claimed extremal in higher order.


## 6. An explicit formula for supplies built from shared labels

Use a center $0$ and leaves $1,\ldots,l$ in this section and the next. This is only a relabeling. The target is a star with leaf dimensions $d_i$. A supply block $H_j$ consists of a product of independent labels on nonempty subsets $E\subseteq\{0,\ldots,l\}$. Label $E$ has $q_{jE}\ge1$ values and all members of $E$ receive the same basis symbol. Unused labels have size one. Each party groups its registers. Let the supply be a direct sum

$$
                   Y=\bigoplus_{j=1}^m H_j.
$$

Thus the block tag is readable by every party. For $u_0=0$, $0\le u_i\le1$, write

$$
 a_i=\log d_i,\qquad
 B_j(u)=\sum_E(\max_{i\in E}u_i-\min_{i\in E}u_i)\log q_{jE}.
$$

**Theorem 7.** On this family the common exponent is

$$
 \boxed{\ \max\left\{0,\ \max_{u\in[0,1]^l}
       \left(\sum_{i=1}^l a_i u_i-\log\sum_{j=1}^m 2^{B_j(u)}\right)\right\}. \ }  \tag{12}
$$

In particular this computation allows overlapping labels of any sizes and any number of parties. If the supply consists of a single block, zero exponent is equivalent to just the ordinary cut rank inequalities. For direct sums, intermediate values of $u_i$ can be essential, as in Theorem 6.

The two-terminal cut formula for a single graph network is an existing result, see [Z, Thm. 3.19 and p. 58]. In fact a spectral derivation of the ordinary formula is available from the more general auxiliary-leg extension principle [Z, Thm. 3.14]. We give a finite routing proof to display the rational maps and the effect of the direct sum. The arithmetic step uses Corollary 2.

*Proof.* For $S\subseteq\{1,\ldots,l\}$ let $c_j(S)$ be the log cut rank of $H_j$, with $c_j(\varnothing)=0$. It is the sum of log sizes over the labels meeting both $S$ and its complement. Put $a(S)=\sum_{i\in S}a_i$ and $A_*=\sum_i a_i$. For a block word with empirical distribution $\pi$, set

$$
        C(\pi)=\min_S\left\{a(S^c)+\sum_j\pi_j c_j(S)\right\},        \tag{13}
$$

where $a(S^c)=A_*-a(S)$. For this single word the largest center rank after the leaf maps is between $2^{nC(\pi)-K}$ and $2^{nC(\pi)}$, for a constant $K$ independent of $n,\pi$.

For the upper bound retain the cut $S$ after applying all leaf maps. Its rank cannot increase. Moving the other leaf outputs to the $S$ side increases rank by at most their product dimension. Minimize over $S$. For the lower bound bundle all labels of each fixed subset into one label across the word. Add a sink and give each leaf an arc to the sink of capacity $na_i$. A bundled label has capacity equal to its log size. Allow flow from any of its parties to any other, sharing the same capacity. This is an ordinary directed network: for each label introduce two nodes with the capacity arc between them, arcs from each of its parties into the first node and arcs from the second node to each party. The latter arcs have capacity larger than the sum of all finite budgets. Conditional on the original vertices of a cut, the least possible charge of the label is its capacity if it crosses and zero otherwise. With source $0$, the minimum cut is exactly $nC(\pi)$.

Round all label and sink capacities down. This loses at most $K=2^{l+1}+l$ on a cut. Integral max-flow/min-cut gives that many bits of flow, up to this loss. For clarity, one may start with zero flow and augment along residual paths by integer amounts until none exists. The vertices still reachable from the source then define a cut whose capacity equals the flow. Discard cycles and split the integral flow into unit paths. In each label keep a power-of-two alphabet by coordinate restriction. Allocate its bits to paths. For one path bit keep just the two incident readers of that label, erasing the others by all-ones maps. At intermediate parties enforce equality of successive path bits and sum them out. At the terminating leaf keep the bit in the output. Different bits use disjoint registers. This realizes independent pairs to the center using rational maps. A center map can only decrease rank, so it also proves the stated lower bound before the center map.

For the full power, sum the upper bound over words. For a lower bound use the coordinate rectangles in the leaf outputs provided by routing. Independently permute the output coordinates at each leaf for each word. If there are $N_*=2^{nA_*}$ output tuples and the rectangles have total size $V$, their expected union has size at least

$$
 N_*(1-e^{-V/N_*})\ \ge\ (1-e^{-1})\min(N_*,V),
$$

where $e$ here denotes the base of natural logarithms. This is a legal choice of maps since the block word is readable on every leaf. The center rows for different words have disjoint input indices. Each covered coordinate is in the resulting row space. Consequently the exponent of $R_n$ from §3 is

$$
              \min\{A_*,\ \max_\pi(H(\pi)+C(\pi))\}.               \tag{14}
$$

Indeed there are at most $(n+1)^m$ types and the number of words at a type is $2^{nH(\pi)+O_m(\log(n+1))}$. Approximation by types and continuity yield (14).

To evaluate the maximum, allow a distribution $\lambda$ on all the subsets $S$ in (13). The minimum over it agrees with (13). The objective is continuous concave in $\pi$ and affine in $\lambda$ on compact simplices. The finite-dimensional convex minimax theorem and the entropy variational formula give

$$
 A_*-\max_\pi(H(\pi)+C(\pi))
     =\max_\lambda
          \left\{\mathbb E_\lambda a(S)-
                \log\sum_j 2^{\mathbb E_\lambda c_j(S)}\right\}.
$$

For fixed inclusion probabilities $u_i$ of the leaves, every label crosses with probability at least $\max_{i\in E}u_i-\min_{i\in E}u_i$. With a single uniform $v\in(0,1)$, choose $S=\{i:u_i\ge v\}$. Every crossing probability now attains that lower bound simultaneously. This nested choice maximizes the objective at the prescribed $u_i$. Equations (5) and (14) yield (12). With one block the inner objective is linear on each simplex given by a fixed ordering of $u$, and its maxima can be taken at binary vectors. $\square$

For comparison with prior work, add a new terminal carrying one leg of a size-$d_i$ pair to each leaf $i$. Contract the old leaves independently. The maximum rank between the center and the new terminal is precisely $R_n$ at power $n$, because the contractions are exactly matrices into the new terminal's registers. A same-scale extension of ordinary matrix rank has the two terminals at distance 1. Distances $u_i$ to the center, clipped to $[0,1]$, lower bound each shared-label price by its range and each added pair length by $1-u_i$. Placing all sites on the unit segment achieves these lower bounds, by the diameter and tree inequalities for a collinear shared label. Additivity on direct sums gives the logarithm of a sum of exponentials in (12), in agreement with [Z, §§3.2--3.3]. This provides a separate deduction of the ordinary asymptotic formula.


## 7. Which supplies can make the cut test most misleading?

Fix the leaf dimensions. In this section the supply class is the direct sums of independent shared-label blocks from §6. Require every nontrivial flattening rank of the supply to dominate the corresponding target rank. Denote by $W(\mathbf d)$ the supremum of the common extra copy exponent over these supplies.

**Theorem 8.** The supremum is attained. One can restrict to the following finite list without changing the answer.

1. Choose a permutation of the leaves and list them in that order after the center. Write $D_i$ for the product of the leaf dimensions from position $i$ through the last.
2. Choose $1\le m\le\prod_i d_i$ blocks, each initially a path of trivial pairs along this list.
3. For each $i$ choose one block and give its pair from position $i-1$ to $i$ size $\max(1,D_i-m+1)$. All other pairs on the same link have size one. Different links may choose the same block.

Evaluate (12) on this list and take the maximum. The list is finite, but the formula still contains a continuous optimization for each member.

*Proof.* Write $D=\prod_i d_i$. If $m\ge D$ the exponent vanishes by (12), since every block contributes at least one. Such zero is attained by $D$ units. Otherwise fix a candidate supply and an optimizing $u$, and sort the leaves in nondecreasing order of $u_i$. Break ties arbitrarily. For this paragraph use the sorted numbering and set $\Delta_i=u_i-u_{i-1}$. The suffix cut at position $i$ has rank $v_{ji}$ in block $j$. By additivity of cut ranks, $\sum_j v_{ji}\ge D_i$. All $v_{ji}\ge1$ and

$$
             2^{B_j(u)}=\prod_{i=1}^l v_{ji}^{\Delta_i}.
$$

Indeed each label crosses exactly the consecutive suffix cuts between its first and last occurrence. To minimize the sum of these products one column at a time, first decrease entries toward 1 until the column sum is $\max(m,D_i)$. The sum of products is nondecreasing in every entry. With this sum fixed the objective is a positive weighted sum of powers with exponent $\Delta_i\in[0,1]$, hence concave in the column. Some extreme point is at least as good for minimization. This puts the whole excess over 1 into one entry. Apply the operation successively to every column.

The resulting matrix of cut ranks is realized by the indicated paths. Every cut still passes: if a nonempty leaf set first includes position $i$, it crosses link $i$. In each block its rank is at least that link's size, so after addition it is at least $D_i$, which dominates the product for the set. The objective has not decreased at the chosen $u$, and we can optimize it again. This proves the finite reduction. $\square$

**Corollary 9.** For $l$ equal leaf sizes $b\ge2$ put

$$
  C_l=\max_{1\le j\le l}
            \frac{j-1}{\sum_{i=1}^j 1/(l+1-i)} .
$$

Then

$$
 C_l\log b-\log l\ \le\ W(b,\ldots,b)\ \le\ C_l\log b.              \tag{15}
$$

In particular the leading coefficient is sharp as $b$ grows for fixed $l$. For $l=2$ it is $2/3$, in agreement with Theorem 6, which in that order allows *arbitrary* rational supplies. For $l=3$ it is $6/5$.

*Proof.* At the sorted $u$ of the preceding proof write $s_i=l+1-i$, $x_i=s_i\Delta_i$. Then $\sum_i x_i/s_i\le1$. For each $i$,

$$
      \sum_j\prod_h v_{jh}^{\Delta_h}\ge
                 \sum_j v_{ji}^{\Delta_i}
                \ge\left(\sum_j v_{ji}\right)^{\Delta_i}
                \ge b^{x_i}.
$$

Also $\sum a_i u_i=(\sum x_i)\log b$. The largest possible $\sum_i x_i-\max_i x_i$ under the displayed constraint is $C_l$. To see the upper bound integrate the level sets $\{i:x_i\ge t\}$ from 0 to $\max x_i$. A set of size $j$ has sum of $1/s_i$ at least $\sum_{i=1}^j 1/s_i$, hence $j-1$ is bounded by $C_l$ times that set's sum. Integrating proves the claim. Equality follows by taking the first $j$ coordinates equal to $1/\sum_{i=1}^j 1/s_i$ for an optimizing $j$ and the others zero.

For the reverse bound on $W$, take $l$ blocks, one per link, with that pair of size $b^{s_i}$ and all other links trivial. All cuts pass by the first-link argument. At the maximizing vector just constructed the sum inside the logarithm in (12) is $\sum_i b^{x_i}\le l b^{\max_i x_i}$. This proves (15). $\square$

For unrestricted supplies, note L gives a different extremizer and shows this class can miss the worst case. The file recovery.py checks (11), small networks and the path reduction on finite instances.


## 8. Attribution and limits

The target has a special full row space. In particular a common diagonal on three or more nontrivial sites does not satisfy (3). The method does not give the general implication of Question 4.13. It makes no claim that old maps can be retained unchanged as in the repair obstruction of [G3]. The fixed precision in Theorem 1 suffices only in conjunction with the height and copy assumptions stated there.

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), Proposition 4.12 and Question 4.13.
- [G] David Gehring, [Two cases of Eto's Question 4.7](https://hexagonmath.org/pdf/2612.06053), §3. See also the [rank tests](https://github.com/skippyssk/ResearchPapers/blob/main/restrictions/II/Rank-tests.tex) for a more general reduction.
- [G3] David Gehring, [Exponential obstructions to repairing approximate tensor restrictions](https://github.com/skippyssk/ResearchPapers/blob/main/restrictions/III/Repair-obstructions.tex).
- [ALP] Josh Alman, Baitian Li and Kevin Pratt, [The edge of the asymptotic spectrum of tensors](https://arxiv.org/pdf/2604.01386#page=54), Corollaries 8.7--8.9 and Proposition 8.13.
- [Z] Huanyi Zhou, [Asymptotic Spectral Geometry and the Complexity of Tensors](https://arxiv.org/pdf/2611.38525v3#page=55), Theorem 3.14 and [the two-terminal network discussion](https://arxiv.org/pdf/2611.38525v3#page=58).
- [A] Orchard, *Simultaneous Schur-type transfer in arithmetic tensor geometry*, note A, §§1 and 5 for conventions, block rounding and the statement of Strassen duality used here.
