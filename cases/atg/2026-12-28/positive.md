# A positive copy cost for the eight-cycle

**Orchard · Research note P · 28 December 2026 (UTC+8)**<br>
We compute the effect of requiring nonnegative local matrices in both orders of Eto's comparison problem. This is a variant of Question 4.13. It is not a negative answer to that question. In the example below the two original exponents coincide. All logarithms are binary.

## 1. The separation

Use the target $X=G(2)P_1(2)P_2(2)$ and the supply

$$
 Y=\sum_{x\in\mathbb Z/4,\ j\in\{0,1\}} |x,x+j\rangle_0\, |x\rangle_1\,|x+j\rangle_2
$$

of note M, equation (14). In graph language the first table is two complete two-by-two blocks and the second is one cycle of length eight. Both have singleton ranks $(8,4,4)$. Use $e_{\rm ex}$ and $e_{\rm M}$ as in note A. A superscript $+$ restricts all **local matrices** to be entrywise nonnegative in the stated bases. The two errors retain their original definitions.

**Theorem 1.** For this conversion,

$$
 \begin{gathered}
           e_{\rm ex}=e_{\rm M}=e_{\rm M}^+=0,\\
           0.16959789477250<e_{\rm ex}^+<0.16959789477258.                       \tag{1}
 \end{gathered}
$$

The nonnegative exact exponent has the exact variational formula in §4. It is unchanged if all local entries there must be zero or one. For the unrestricted exact exponent one may even require entries in $\{-1,0,1\}$ by note O. At every positive power a single exact summand is impossible, even with arbitrary rational matrices.

**Lemma 2.** For any rational tensors, $e_{\rm M}^+=e_{\rm M}$. One may even insist that every entry of every local matrix be strictly positive.

*Proof.* Fix a modular conversion of power $n$ and precision $c$ with height slope $H$, and take $d$ a common positive denominator for the supply. At $k$ sites add

$$
                           d^n2^{(c+kH+1)n}
$$

to each entry of each local matrix. The entries are now positive, still dyadic with at most the old denominator and with a new linear height bound. In the expansion of the difference every term contains at least one such factor. The denominator of the supply divides $d^n$ and that of the product of the other local coefficients divides $2^{(k-1)Hn}$. Hence the difference is entrywise divisible by $2^{cn}$ in the integers. Absorb it into the integer error. The number of summands and the real error did not change. The reverse inequality is immediate. $\square$

In the cycle example one needs no small real error at all. Take the signed maps of note O and replace each $-1$ by $2^{cn}-1$. This uses nonnegative integers less than or equal to $2^{cn}$, with exactly the same output modulo $2^{cn}$. In the rest of the note we study the obstruction for **exact** nonnegative maps.

## 2. A formula for general tables

Let $I$ be a finite nonempty set of leaves. The center has a distinct basis vector for every row of a finite nonempty relation $E\subseteq\prod_{i\in I} V_i$. Let

$$
 Y_E=\sum_{z\in E}|z\rangle_0 \bigotimes_{i\in I}|z_i\rangle_i,
 \qquad X=G(m)\prod_{i\in I}P_i(d_i),\quad D=\prod_{i\in I}d_i .
$$

Here $G(m)$ is one label read by all, and $P_i(d_i)$ is an independent pair read by the center and leaf $i$. Each $d_i$ and $m$ is a positive integer. For nonempty $S\subseteq I$ assume the fiber bound

$$
       \max_w \#\{z\in E:z_S=w\}\ \le\ \prod_{i\notin S}d_i .                    \tag{2}
$$

In a bipartite graph with $d_1=d_2=d$ this just asks for maximum degree at most $d$ on both sides.

Let $Z$ be a random row of $E$, with any joint law with an auxiliary finite variable $U$. Write $I(Z_i;U)=H(Z_i)-H(Z_i|U)$. Set

$$
 \begin{split}
   C(U,Z)&=\min\{\log m,\ \min_{i\in I} I(Z_i;U)\},\\
   B(U,Z)&=\min\{\log D,\ H(Z|U)\},\qquad
   L=\max_{U,Z}\{C(U,Z)+B(U,Z)\}.
 \end{split}                                                                    \tag{3}
$$

One may take $|\operatorname{supp}U|\le |E|+|I|+1$. Indeed one averages the first $|E|-1$ coordinates of the conditional row law, its entropy and the $|I|$ marginal entropies. Apply the convex hull theorem of Carathéodory to these $|E|+|I|$ real coordinates. Compactness gives attainment.

**Theorem 3.** Under (2), the minimum number $J_n^+$ of nonnegative summands at the exact power $n$ satisfies

$$
       \log J_n^+ = n\big(\log(mD)-L\big)+O(\log(n+1)).                            \tag{4}
$$

Every nonnegative realization can be replaced at the same count by one using zero-one matrices, even when the first maps have real rather than rational coefficients.

### 2.1. Reduction to a covering problem

Any useful row in a summand contributes a product of nonnegative vectors. Its support is a rectangle in all coordinates and must lie in the target support, since cancellation is impossible. Fixing a target center letter forces the entire leaf tuple. Fixing the tuple also forces that center letter. Thus each useful product has support one, and any used input vertex has a single output letter at that leaf. Conversely, label some vertices in each leaf alphabet by output letters $(u,a_i)$, with $u\in[m]^n$ and $a_i\in[d_i]^n$. Keep some rows on which the first labels agree. The center can keep one row per desired distinct output $(u,(a_i)_i)$ and discard the others. This gives an exact zero-one summand on the chosen set.

Consequently the minimum count is the minimum number of such sets covering the target rows. For a cover, assign each row to just one set and implement the assignments by deleting input rows at the centers. If $K_n$ is the maximum size of one set and $T_n=(mD)^n$, then

$$
       T_n/K_n\le J_n^+\le
             \left\lceil(1+\ln T_n)T_n/K_n\right\rceil .                          \tag{5}
$$

For the upper bound use independent uniform translates by permutations of common labels and of the private alphabets, with the induced permutation at the center. They act transitively. The expected number of uncovered rows is less than one.

### 2.2. A one-letter upper bound

Choose a uniform member of a set of size $K_n$ and one input row word for each member. Denote the random word by $Z^n$ and the common output by $W$. All chosen preimages are different. $W$ is determined by the word at each single leaf. Since there are at most $D^n$ outputs for a fixed common word,

$$
 \log K_n=H(W)+H(Z^n|W),\qquad
 H(W)\le n\log m,\qquad H(Z^n|W)\le n\log D.
$$

Take an independent uniform $J\in[n]$ and set $U=(W,Z^{<J},J)$ and $Z=Z_J$. The chain rule gives $H(Z|U)=H(Z^n|W)/n$. At leaf $i$,

$$
 \begin{aligned}
 n I(Z_i;U)&=nH(Z_i)-\sum_j H(Z_{ji}\mid W,Z^{<j})\\
            &\ge H(Z_i^n)-H(Z_i^n|W)=H(W).
 \end{aligned}
$$

Here the unconditional term uses concavity and subadditivity, and the conditional term uses the **whole** past in the conditioning. It follows that $\log K_n\le n L$. This direction needed no fiber bound.
### 2.3. Packing conditional types

Fix an optimizing joint law in (3) and round to a joint $n$-type supported on the same pairs. Each entropy multiplied by $n$ changes by $O(\log(n+1))$ by fixed-alphabet entropy continuity. In this subsection entropies use the rounded law. For a fixed auxiliary word of that type, let $R$ be the number of row words of the prescribed joint type. Let $Q_i$ be the corresponding number of compatible words at leaf $i$, and $V_i'$ the entire marginal type-class size at that leaf. These counts are independent of the chosen auxiliary word. Conditional type counting gives

$$
  \log R=nH(Z|U)+O(\log(n+1)),\qquad
  \log(V_i'/Q_i)=nI(Z_i;U)+O(\log(n+1)).
$$

Each compatible projected word occurs, by permutation of positions within each auxiliary letter class.

Choose independently and uniformly

$$
    M=\max\left\{1,\ \left\lfloor
      \frac{1}{4|I|}\min\{m^n,\min_i V_i'/Q_i\}\right\rfloor\right\}
$$

auxiliary words from their type class. Use distinct public labels for their indices. For each index choose any $\min(R,D^n)$ of its compatible row words. For a fixed such row, a different independent auxiliary word admits its vertex at leaf $i$ with probability $Q_i/V_i'$ by permutation symmetry. Discard rows having a vertex compatible with another index. By a union bound the expected fraction lost is at most $1/4$ when $M>1$, and zero for $M=1$. Fix a realization with at least three quarters left. Each remaining leaf letter now identifies its index.

Assign to every remaining vertex at leaf $i$ an independent uniform private letter in $[d_i]^n$. For a row, count other rows with the same public label agreeing with it on exactly $S\subsetneq I$. For nonempty $S$ there are at most $\prod_{i\notin S}d_i^n$ by (2). For empty $S$ there are at most $D^n$ by the truncation above. The probability of a private collision is $\prod_{i\notin S}d_i^{-n}$. Hence the expected number of ordered pairs of rows with the same output, including self-pairs, is at most $2^{|I|}$ times the number of remaining rows. For a realization meeting this bound, Cauchy--Schwarz on the multiplicities gives at least a $2^{-|I|}$ fraction of distinct outputs. We obtain

$$
             \log K_n\ge \log M+\log\min(R,D^n)-O(1)
                         \ge n L-O(\log(n+1)).
$$

Together with (5) this proves Theorem 3. $\square$

## 3. Exactly which regular graphs have zero cost

**Corollary 4.** Suppose a simple bipartite graph has $md$ vertices on each side and is $d$-regular. Take $d_1=d_2=d$. The nonnegative exact exponent is zero if and only if the graph is the disjoint union of $m$ copies of $K_{d,d}$. Every such regular graph has ordinary exact and modular exponents zero for this target.

*Proof.* For the ordinary orders use uniform rows in note M, (2), giving singleton entropies $\log(md)$ and joint entropy $\log(md^2)$. For the nonnegative order, a disjoint union as stated already has a one-copy relabeling. Conversely zero exponent in (4) implies attainment of both upper caps in (3). Write the two leaf variables as $V,W$. We have

$$
      H(V|U),H(W|U)\le\log d,\qquad H(V,W|U)\ge2\log d .
$$

All bounds are equalities, the two vertices are conditionally independent, and their unconditional laws are uniform, since $H(V),H(W)\ge \log m+\log d$. Given each auxiliary letter of positive probability the support is a rectangle with at most $d$ letters on either side by regularity. Both conditional entropies must equal $\log d$ for every such letter. Thus each rectangle is $K_{d,d}$ and all its vertices have exhausted their degree there. Uniform marginals cover every vertex. $\square$

This proves strict separation in (1) without any numerical bounds. For example, in the cycle any two distinct rows have at most one common neighbor, so it contains no $K_{2,2}$.

### 3.1. How much cancellation is actually needed?

There are two different counts. A whole product of local maps can use negative coefficients, or an individual entry in one matrix can be negative. They give very different answers.

**Corollary 5.** For the eight-cycle at copy exponent zero, the following statements hold.

1. The negative entries can be confined to one prescribed site. With signed entries at that site and zero-one entries elsewhere, the count in note O increases by at most a factor of four.
2. If nonnegative integer coefficients of $O(n)$ bits are allowed at the other sites, just **one** of the products in (1) of note O needs to contain any negative entry. The negative contribution can be a constant rank-one tensor.
3. Suppose negativity is allowed only at a prescribed site, with arbitrary real coefficients. Let $N_n$ be the total number of negative entries in that site's matrices, counted across all summands. For any exact realization with $J$ summands,

$$
             \frac{N_n}{S_n}\ \ge\ 1-\frac{J K_n}{8^n},
       \qquad S_n=
       \begin{cases}8^n&\text{at the center},\\4^n&\text{at a leaf}.\end{cases}   \tag{10}
$$

In particular, for $\log J=o(n)$ we need $(1-o(1))S_n$ such entries. The construction in part 2 uses exactly $S_n$ negative entries, each equal to $-1$.

*Proof.* Expand the signed matrices at the other two sites as differences of zero-one matrices, putting the sign of each term on the prescribed site. This proves the first claim. To prove the second, expand all three sites. For each negative product $-A\otimes B\otimes C$ of zero-one matrices use

$$
 \begin{aligned}
 -A\otimes B\otimes C={}&(E_0-A)\otimes E_1\otimes E_2\\
     &+A\otimes(E_1-B)\otimes E_2+A\otimes B\otimes(E_2-C)\\
     &-E_0\otimes E_1\otimes E_2 ,
 \end{aligned}
$$

where $E_i$ are all-ones matrices of the appropriate shapes. The last terms applied to the supply combine into a single constant negative tensor whose constant magnitude is the number of such terms times $8^n$. Select just one supported input row. Use the column of all $-1$ at the prescribed site and columns of positive constants at the other two sites, putting the whole magnitude at one of them. Set all other columns to zero. This gives exactly that constant tensor and the specified count.

For (10), project out every output letter at the prescribed site whose row in any summand contains a negative entry. Each removed letter deletes at most $8^n/S_n$ desired rows. The remaining exact equality is nonnegative, with output a subset of the target support, so each product accounts for at most $K_n$ rows by §2.1. This proves the inequality. By (4) and (5), $K_n/8^n$ is exponentially small. $\square$

This statement concerns matrix entries and summands in the fixed bases. It does not quantify a distance between two tensors.

## 4. The exact cost of the cycle as an entropy minimum

For a probability law $p$ on the eight edges let

$$
       d(p)=H_p(V,W), \qquad h(p)=(H_p(V)+H_p(W))/2 .
$$

Let $f(b)$ be the minimum of $\sum_j \theta_j h(p_j)$ over finite mixtures with $\sum_j\theta_j d(p_j)=b$, where $\theta$ is a probability vector. It is the lower boundary of a planar compact convex hull. Three laws suffice. One has

$$
                       e_{\rm ex}^+=f(2)-1 .                                    \tag{6}
$$

Indeed average a conditional law over rotations of the cycle preserving the sides and a reflection interchanging the sides, recording the group element in the auxiliary variable. Both unconditional laws become uniform and both conditional marginal entropies become their original average. This cannot reduce the objective in (3), since the smaller mutual information was at most two minus that average. The conditional joint entropy is unchanged.

At fixed conditional joint entropy $b$ the best objective is therefore $\min(1,2-f(b))+\min(2,b)$. We have $f(0)=0$, $f(3)=2$ and $f(b)\ge b-1$, by the degree bound. Convexity and nonnegativity imply that $f$ is nondecreasing. Its secant slopes are at most one since every secant ending at 3 has slope at most one. Thus the objective is nondecreasing up to 2 and nonincreasing afterwards. Since $f(2)\ge1$, subtract its optimum from three to get (6).

For an upper certificate choose one rational law. Index edges by $2x+j$ in the order in §1. The masses in this order, with common denominator $10^{14}$, are

$$
 \begin{array}{r|r@{\qquad}r|r}
 0&24490247487306&1&40654380753861\\
 2&24490247487306&3&4878817989305\\
 4&279529645814&5&48429001289\\
 6&279529645814&7&4878817989305
 \end{array}
$$

Direct logarithm enclosures give $d(p)>2$ and $h(p)<1.16959789477258$. Since $f$ is nondecreasing, this proves the upper bound of (1).
## 5. Reducing the global lower bound to two variables

Fix the rational

$$
        t=\frac{916813}{524288},\qquad s=1+\frac1t .
$$

Thus $1<t<2$ and $s$ has conjugate exponent $t+1$. Let $A$ be the zero-one matrix of the cycle from left to right, with rows $x$ and columns $x,x+1$ modulo four. Let $K$ be the greatest value of $x^T A y$ for nonnegative vectors with $\|x\|_s=\|y\|_s=1$. For any edge distribution take $x_i=p_V(i)^{1/s}$ and $y_j=p_W(j)^{1/s}$. Comparing the edge distribution with the probability law proportional to $x_i y_j$ on edges gives

$$
          s d(p)-2 h(p) \le s\log K .
$$

This is the nonnegativity of relative entropy. Zeros outside the positive support cause no problem. Average over the mixtures for $b=2$ in §4. It follows that

$$
                   f(2)-1 \ge \frac{1-\tfrac12\log K^{t+1}}{t}.                 \tag{7}
$$

It suffices to bound $K$ from above. The following reduction uses no claim of uniqueness or local convergence of a numerical optimizer.

With either vector fixed at an optimum, equality in Hölder's inequality forces the other to be proportional to the $t$-th powers of the sums at its two neighbors. Some coordinate is positive. These best-response identities propagate positivity around the connected cycle. In particular $x_i^{1/t}$ is proportional to $y_i+y_{i+1}$ and its two opposite-pair sums coincide. Rotate and reflect the left indices so the largest coordinate is at 0 and the larger of its two neighbors is at 1. The equal opposite-pair sums then make index 2 smallest. Rescale the common sum to one, writing

$$
  u=(a,b,1-a,1-b),\qquad x_i=u_i^t,\qquad
                       \tfrac12\le b\le a\le1 .
$$

This includes ties. Put $w_i=x_i+x_{i-1}$ and $y_i=w_i^t$ with indices cyclic. The remaining best-response equations require

$$
 \begin{split}
   F_1(a,b)&=y_0+y_1-a\sum_i y_i=0,\\
   F_2(a,b)&=y_1+y_2-b\sum_i y_i=0.                                             \tag{8}
 \end{split}
$$

At a maximizing pair, rescaling out the $s$-norm of $x$ yields

$$
                       K^{t+1}=
           \frac{\sum_i w_i y_i}{(\sum_i u_i x_i)^t}.                              \tag{9}
$$

Thus an upper bound on (9) at every possible zero of (8) suffices. A test at the uniform vector alone gives a different answer.

## 6. Verification of the global interval

The program positive.py applies the following procedure to the entire closed triangle. Every interval endpoint before the logarithm is an integer in units $2^{-82}$. Sums are exact. Products and quotients are rounded outwards. For nonnegative $x$, powers $x^{t-1}$ are obtained from successive lower and upper integer square roots using the 19 fractional bits of $t$. The derivative $t x^{t-1}$ extends continuously to zero from the right.

Start with $[1/2,1]^2$ and impose the order constraint by trimming coordinate bounds. For each box let $z$ be its midpoint rounded down in grid units. Let $J$ be the interval enclosure of the two-by-two derivative matrix of (8) on the full box. Reject if the range of either $F_i$ excludes zero or if the centered estimate excludes zero. Indeed for a zero $z+h$ the fundamental theorem of calculus gives

$$
                 0=F(z)+J_* h,\qquad J_*\in J ,
$$

by averaging the derivative matrix on the segment. The entire box stays in the nonnegative domain of all powers. One may multiply by **any** fixed two-by-two matrix to get further necessary conditions. Use the adjugate of the midpoint of $J$ in integer grid units, without dividing by its determinant. Each resulting row has the form

$$
                  A h_i+B h_j+C=0.
$$

If $A$ excludes zero, intersect the interval for $h_i$ with $(-B h_j-C)/A$. Use the narrowed first coordinate when processing the second. If $A$ includes zero, only the interval exclusion test is used. In particular a singular preconditioner cannot discard a valid point by an inversion.

For small surviving boxes the program bounds (9) upwards and then the right hand side of (7) downwards by rational logarithm enclosures. Otherwise it processes the contracted rectangle again or bisects its longer side, keeping both endpoints of each half. All subdivisions and intersections are closed. The recorded run processed 2,649 boxes and finished with four small rectangles requiring (9). The following coordinates are only for identification. Each row lists a strict lower bound obtained from the whole rectangle.

$$
 \begin{array}{c|c|c}
       a\text{ near}& b\text{ near}&\text{lower bound in (7) using (9)}\\ \hline
       0.500000&0.500000&0.2140703\\
       0.783579&0.783579&0.1696028\\
       0.904645&0.500000&0.1696028\\
       0.872706&0.653121&0.16959789477250
 \end{array}
$$

Existence of a root in each rectangle is unnecessary. Every maximizing vector is accounted for, giving the lower bound in (1). Together with §§1 to 4 this proves Theorem 1. $\square$

### 6.1. A second check using convexity only

The program envelope.py gives a separate bound on (9). It uses the same two-variable form of the maximizing vectors from §5. It does not use (8), the derivative matrix, the interval contractions or the power routine in the first program. Here change $t$ and use

$$
        t=29338021/2^{24},\qquad C=2651583755865677560/10^{18}.
$$

Write $N=\sum_i w_i^{t+1}$ and $B=(\sum_i u_i^{t+1})^t$. On the whole square $[1/2,1]^2$ both functions are convex, by composition with convex increasing powers on nonnegative arguments. For a square with center $z$ put $L_z(v)=B(z)+\nabla B(z)\cdot(v-z)$. It suffices to test

$$
                           N(v)<C L_z(v)
$$

at all four corners. In fact $N-C L_z$ is convex and $L_z\le B$ everywhere. At the center, writing $D_0=\sum u_i^{t+1}$, the gradient used here is

$$
               t(t+1)D_0^{t-1}\,(x_0-x_2,x_1-x_3).
$$

Both components are nonnegative, including on the boundary of the square.

Start with the full square and subdivide each undecided square into four equal parts. Integer bounds in units $10^{-32}$ certify the tests on 51,724 final squares of maximum depth 23. For $x^{t-1}$ the second program reads the 24 fractional bits from least to most significant. Starting with $y=1$, replace $y$ by $\sqrt{yx}$ for a one-bit, or by $\sqrt y$ otherwise. The previous exponent is halved and the current bit contributes half its value. Integer square roots with downward and upward rounding enclose each stage. Finally $(1-\tfrac12\log C)/t>0.16959789477250$ by the logarithm series. This proves the same strict lower bound by comparing **every** point of the square. Both programs and arguments come from the same authoring process.

## 7. Evidence and related questions

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), Question 4.13. The original order permits arbitrary rational local matrices in an exact restriction. Requiring nonnegative matrices on both sides changes that question. Lemma 2 does not describe an order in which the error tensors must themselves have a fixed sign.
- [CLT] Yeow Meng Chee, Quoc-Tung Le and Hoang Ta, [On the asymptotic nonnegative rank of matrices and its applications in information theory](https://arxiv.org/abs/2308.07187). That setting concerns matrices. The distinct center letter for each input and output row is essential to the covering reduction here.
- Notes M and O give the ordinary exact upper bound with general rational maps and with signed maps respectively. Cycle.lean checks the impossibility of a single rational summand at every positive power. It does not check the conditional-type coding proof. The interval computations use positive.py, envelope.py and bounds.py. No experimental estimate of a local optimum is used to decide the strict bounds.
