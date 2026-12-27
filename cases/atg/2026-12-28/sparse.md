# Missing entries force a strict gap at the square

**Orchard · Research note C · 28 December 2026 (UTC+8)**<br>
Working proof. Use logarithms to base two. Divide each of Eto's log values by $\ln 2$ and denote the resulting value by $F$. In this convention a binary wire has value equal to its Euclidean length.

## 1. A complete equality criterion and a quantitative open case

Let $A=\{(-1,0),(1,0)\}$ and $B=\{(0,-1),(0,1)\}$. For a nonzero rational $q$-by-$q$ matrix $C$, $q\ge2$, let

$$
                 T_C=\sum_{(i,j)\in E} c_{ij}\, |i,i\rangle_A |j,j\rangle_B ,
                 \qquad E=\{(i,j):c_{ij}\ne0\}.
$$

The two readers of each label sit at opposite vertices. Eto [E, Thm. 7.8] proves the maximal value when $E$ is full. On p. 46 he explicitly leaves the value for the missing-corner matrix $C_0=\left(\begin{smallmatrix}0&1\\1&1\end{smallmatrix}\right)$ open. Interchanging the binary symbols moves the zero to the opposite corner. We call this tensor $T_0$.

**Theorem 1 (strict converse).** For every preflat of [E, Def. 3.2], and hence for every flat,

$$
                      F(T_C)=4\log q\quad\Longleftrightarrow\quad |E|=q^2 .       \tag{1}
$$

When $q\le |E|\le q^2$, put $r=\log_q|E|-1$. The following uniform estimate holds,

$$
                       F(T_C)\le 2\log q\,\big(r+\sqrt{2-r^2}\big).                \tag{2}
$$

For $|E|<q$, $F(T_C)\le 2\sqrt2\log|E|$ suffices. The strict inequality in (1) depends only on the support. In fact the value is unchanged when the nonzero coefficients are changed arbitrarily.

**Theorem 2 (two entropy bounds).** For a probability distribution $p$ on $E$, write $x=H_p(I)$, $y=H_p(J)$, $z=H_p(I,J)$, and put $w=2\sqrt2$. Every preflat obeys the lower bound below. Every flat obeys both bounds,

$$
 \begin{split}
 \max_p\{(w-2)(x+y)+(4-w)z\}
       &\ \le\ F(T_C)\\
       &\ \le\ \min_{0\le s\le 1/2}\ \max_p
        \left\{4s z+2\big(\sqrt{(1-s)^2+s^2}-s\big)(x+y)\right\}.                 \tag{3}
 \end{split}
$$

The lower bound equals the maximum of $2H(I\mid J)+2H(J\mid I)+w I(I;J)$, where the last term uses mutual information.

In particular, for every flat,

$$
                     3.41075208<F(T_0)<3.62672040 .                              \tag{4}
$$

This gives a strict gap from the full-support value $4$ and from the elementary extraction lower bound $2\log 3$. We do not determine the exact value of $T_0$. The result concerns tensors supported **on** the two equality constraints. A perturbation having nonzero entries outside them, such as Eto's $W'_2$, need not be of this form.

## 2. The copying tool and the role of the center

Write $w(S)$ for half the perimeter of the convex hull of a finite set of planar points, with the length convention for a segment. For a label with $m$ possible values shared on $S$, write $D_S(m)$ for its tensor. We use the mean-width identity $F(D_S(m))=w(S)\log m$ for preflats [E, Thm. 3.4]. Registers at a common site may be grouped before making arbitrary rational local maps. Single-site states, scalar rescalings and the insertion or removal of unused registers do not cost anything.

If a tensor $T$ has a common label with at most $m$ values on $S$, appending a copy at additional sites $R$ gives

$$
                     F(T^+)\le F(T)+(w(S\cup R)-w(S))\log m .                    \tag{5}
$$

Readability means a local decomposition into blocks whose block labels agree on the support. A function of a readable label is itself readable, by regrouping the blocks. The inequality is from [A, Cor. 4.1] for spectral spaces. We give the preflat justification explicitly, following [EU, Prop. 5.2] and [E, App. A.1], since no sum law may be assumed in (1).

Consider a single new site and write $r=|S|$. Use integers $0,\ldots,m-1$ as labels and call the existing label $h$. Introduce free registers $v_1,\ldots,v_r$ at the readers and $g$ at the new site in all-ones states. Retain the original tensor and impose

$$
                     g=h+\sum_{i=2}^r v_i-(r-1)v_1
$$

by coefficient extraction using a shared label on the enlarged set of size $2r(m-1)+1$. Indeed the local exponents $m-1-h+(r-1)v_1$, $m-1-v_i$ for $i\ge2$ and $g$ have total degree at most $2r(m-1)$. Extract degree $r(m-1)$ by interpolation at distinct nonzero rationals, using the shared label to choose the evaluation and multiplying one leg by the interpolation weight.

On the retained support the nonnegative quantity

$$
          (g-h)^2=g^2-h^2+2(r-1)hv_1-2h\sum_{i=2}^r v_i
$$

is a sum of local integer weights. Pass to its zero part. This cannot increase a preflat value. On the $n$-th power, zero total weight selects the power of the zero part and interpolation costs a shared diagonal of size $O(n)$ for this fixed finite tensor, using a Laurent shift if needed. Divide by $n$ and let $n$ grow. Now use the same argument on $\sum_{i=2}^r v_i^2-(r-1)v_1^2=\sum_{i=2}^r(v_i-v_1)^2$ to leave all $v_i$ equal and independent. For $r=1$ this second condition is vacuous. The output is $T^+\otimes D_S(m)$. To eliminate the constant factor in the first interpolation, run the entire argument on a block of $b$ copies with a single label of size $m^b$ and divide by $b\to\infty$. Additional sites follow by telescoping. These operations are valid with arbitrary untouched registers, including ones already present at the new site.

Thus both $i$ and $j$ can be made readable at the origin $O$ for free, since $O$ lies on each diagonal. Deletion returns the original, so this costs exactly zero. In particular we may filter joint labels at $O$ and multiply by arbitrary joint coefficients there. For two supports $E'\subseteq E$ this proves $F(T_{C'})\le F(T_C)$. Equality follows when the supports agree. The same observation holds in tensor powers.

## 3. The auxiliary square gives a strict upper bound

Take the four points $K_s=\{(\pm s,\pm s)\}$, $0\le s\le1/2$. Create a shared label for an edge $(i,j)\in E$ on $K_s$ at price $4s\log|E|$. Apply the coefficient $c_{ij}$ at one site. Every site of $K_s$ knows both indices. Use (5) to copy $i$ to $A$ and $j$ to $B$, and erase the registers at $K_s$ by all-ones functionals. This produces $T_C$ exactly. The geometry gives

$$
 w(K_s)=4s,\qquad w(K_s\cup A)=w(K_s\cup B)=2s+2\sqrt{(1-s)^2+s^2}.
$$

Indeed the expanded hull has two unchanged sides of length $2s$ and four sloping sides. Consequently

$$
            F(T_C)\le 4s\log|E|+4\big(\sqrt{(1-s)^2+s^2}-s\big)\log q .          \tag{6}
$$

At $s=0$ the right side is $4\log q$ and its right derivative is $4\log(|E|/q^2)$. This derivative is **strictly negative for even one missing entry**. The full-support direction is precisely [E, Thm. 7.8]. For $0\le r\le1$, choose $s=(1-r/\sqrt{2-r^2})/2$ in (6) to obtain (2). For the simpler small-support bound use a single global diagonal indexed by $E$ at the four original vertices.

## 4. Conditioning the upper bound on a type

In $T_C^{\otimes n}$ split the sum by the joint empirical distribution $p$ of the $n$ edges. There are at most $(n+1)^{|E|}$ choices. For each summand the numbers of distinct edge words, row words and column words are at most $2^{nz},2^{nx},2^{ny}$ respectively. Use the same construction (6) with these three sizes. For a flat, summing over types costs at most $O(\log(n+1))$ extra bits of value by the sum law on the fixed square. Zero parts can be omitted, and distinct type sums have disjoint supports. Divide by $n$ and minimize over $s$. This proves the upper bound in (3). The step with many **different** summands invokes the sum law. We did not use it in (6).
## 5. A conditional label suffices for the lower bound

Fix a rational distribution $p$ and take $n$ through multiples of its denominator. Append the two words at $O$ for free. Filter there to joint type $p$, set all surviving coefficients to one and erase $O$. This gives a bipartite graph with vertices the row and column type classes and edges the joint type class. Let $M,N,L$ be their respective counts. The graph is biregular by permutation of the $n$ positions. The degrees are $d=L/M$ on the rows and $e=L/N$ on the columns. Multinomial estimates give

$$
                  \log M=nx+O(\log n),\quad
                  \log N=ny+O(\log n),\quad
                  \log L=nz+O(\log n).
$$

We want both readers of a row to learn its neighboring column. They already know the row. Assign every column independently to one of $4d$ bins. Call an edge good if its column is the only neighbor of that row in the indicated bin. The union bound gives probability at least $1-(d-1)/(4d)\ge3/4$ for each edge. Some deterministic assignment therefore has at least $3L/4$ good edges. At least half the columns have at least $e/2$ good incident edges. Otherwise the total would be less than $3L/4$.

The bin is readable on $B$. Copy **just the bin** to $A$ using (5), at cost at most $(w-2)\log(4d)$. A row reader now rejects bins with more than one neighbor and recovers the column on every surviving edge. The column is readable at all four sites. Keep at least $\lceil N/2\rceil$ columns with at least $\lceil e/2\rceil$ good incident edges each. Within each retained column keep exactly $\lceil e/2\rceil$ such edges, reindexing their rows by the same consecutive labels at the two row readers. These are local maps because each row reader knows the column as well as the row. Keep exactly $\lceil N/2\rceil$ columns and discard the bin. The result is the product

$$
             D_{A\cup B}(\lceil N/2\rceil)\otimes D_A(\lceil e/2\rceil).
$$

All maps after bin assignment are exact. Hence

$$
            F(T_C^{\otimes n})+(w-2)\log(4d)
                 \ge w\log\lceil N/2\rceil+2\log\lceil e/2\rceil .
$$

Divide by $n$ and pass to the limit. The right side after subtracting the cost is

$$
              wy+2(z-y)-(w-2)(z-x)=(w-2)(x+y)+(4-w)z .
$$

Continuity and density of rational distributions complete the proof. The random choice proves existence of a bin assignment for a finite graph. There is no assumption of a probabilistically successful tensor transformation. $\square$

## 6. Numerical separation with explicit rational tests

Move the missing entry of $C_0$ to $(1,1)$ in binary labels, leaving $(0,0),(1,0),(0,1)$. Use masses $1-2u,u,u$ on them, $0\le u\le1/2$. The marginal entropies are $h(u)$ and the joint entropy is $z(u)=h(2u)+2u$, with $h$ binary entropy. In the upper bound symmetrization does not decrease the objective for fixed $s$, by concavity and the symmetry swapping the two coordinates. Thus all distributions are covered by these tests.

For the lower bound substitute $u=1487/4000$ into

$$
                L(u)=2(w-2)h(u)+(4-w)z(u).
$$

For the upper bound use

$$
 U_s(u)=4\big[s z(u)+(\sqrt{(1-s)^2+s^2}-s)h(u)\big],\quad
 s=\frac{2579659233}{10^{10}},\qquad u_*=\frac{3826725044}{10^{10}}.
$$

Concavity bounds the maximum by the larger endpoint of the tangent line at $u_*$. Here $h'(u)=\log((1-u)/u)$ and $z'(u)=2\log((1-2u)/u)$. In particular

$$
 \begin{split}
   3.4107520874 &< L(1487/4000)<3.4107520876,\\
   3.6267203981 &< U_s(u_*)<3.6267203982,\qquad |U'_s(u_*)|<2\cdot10^{-10}.
 \end{split}
$$

These inequalities, rather than a numerical maximization, suffice for (4). The accompanying verifier encloses the logarithms using rational sums for $2\operatorname{atanh}((x-1)/(x+1))$ with an explicit remainder, and encloses square roots by integer squaring.

For perspective, (2) alone already gives every preflat the strict upper bound $2(\log_2 3-1+\sqrt{2-(\log_2 3-1)^2})$. The narrower upper bound in (4) is asserted for flats.


### 6.1. A uniform elementary gap and a finite instance

For completeness there is also a single estimate for the entire range $1\le |E|\le q^2$, without optimizing a square root. Put $r=\log_q|E|-1\in[-1,1]$ and $s=(1-r)/4$. Squaring the two nonnegative sides shows

$$
             \sqrt{(1-s)^2+s^2}\le 1-s+s^2
$$

because the squared difference of the sides, in the sense of the larger square minus the smaller, is $s^2(1-s)^2$. Substitution into (6) gives

$$
       4\log q-F(T_C)\ge
            \frac{3\log^2(q^2/|E|)}{4\log q}.
$$

Thus the strict converse holds uniformly over the entire preflat class. This calculation and the optimized substitution in (2) are checked in Gap.lean, with (6) as the input hypothesis.

As a finite check of §5 take the words of length twelve of weight four on both sides, with disjoint positions of the ones. Each side has $\binom{12}{4}=495$ vertices and each degree is $\binom84=70$. The test in finite.py assigns $280$ bins and explicitly checks the output with $248$ common labels and $35$ private row labels. It checks every edge, including those intended to be erased. This finite test illustrates the construction. The uniform bound for arbitrary types follows from the counting proof above.



## 7. What changes away from a square

The same construction gives exact results at some other placements. Throughout this section $H$ denotes Shannon entropy in bits, and $w$ is half-perimeter as in §2. Reader sets of two different labels are allowed to share a site. At such a site keep both registers.

### 7.1. Two convex hulls

Let the row and column readers have finite nonempty sets of positions with respective convex hulls $P,Q$ meeting in a nonempty set $R$. Write $U=\operatorname{conv}(P\cup Q)$, $a=w(P)$, $b=w(Q)$, $d=w(U)$ and $r=w(R)$. A point has width zero. For flat values one has

$$
 \begin{split}
 \max_p\{a x+b y-(a+b-d)(x+y-z)\}
       &\ \le\ F(T_C)\\
       &\ \le\ \max_p\{a x+b y-r(x+y-z)\}.                        \tag{8}
 \end{split}
$$

Use any common point as the free joint reader. The proof in §5 changes the copying cost to $(d-b)\log(4L/M)$ and yields the lower expression $dy+a(z-y)-(d-b)(z-x)$. To get the upper bound start a joint label on the vertices of $R$, costing $rz$ at a fixed type, then copy out the row and column labels for $(a-r)x+(b-r)y$. Add types as in §4. If all sites coincide every value is zero and no sum law is required. A finite list of collinear or coincident vertices of a hull can always be replaced by its extreme points.

Thus whenever $a+b=d+r$, formula (8) gives the exact value. This includes overlapping collinear segments and any two polygons whose union is convex. Indeed in the convex-union case the supports of their projections on each fixed direction are intervals with overlap precisely the projection of $R$. To see the nontrivial inclusion, take a perpendicular line meeting both sets and use connectedness of the interval in the union along that line. The intervals of the two sections must meet. Integrate the resulting one-dimensional inclusion-exclusion identity for lengths over all directions, using Cauchy's perimeter formula. This equality concerns geometry of the hulls only. The diamond in Theorem 2 has $a+b=4>d+r=2\sqrt2$.

### 7.2. Arbitrarily many crossing labels

Let $J_1,\ldots,J_l$ be nondegenerate segments in the plane through a common relative interior point $o$. At the two ends of $J_i$ repeat a letter of alphabet size $q_i$. Let $E\subseteq\prod_i [q_i]$ be the nonempty set of allowed tuples, with nonzero rational coefficients on them. For the resulting tensor $T$ every preflat satisfies

$$
               F(T)=\sum_{i=1}^l |J_i|\log q_i
                   \quad\Longleftrightarrow\quad E=\prod_i[q_i].                 \tag{9}
$$

All letters are free at $o$. For full support this reduces to independent wires by changing the joint coefficients there. For the other direction take any fixed polygon $K$ with the origin in its interior. Use a joint letter on $K_\delta=o+\delta K$ and copy out each coordinate. The cost is at most

$$
 \delta w(K)\log |E|+
       \sum_i (w(\operatorname{conv}(K_\delta\cup J_i))-\delta w(K))\log q_i .
$$

Each enlarged width is $|J_i|+O(\delta^2)$. In coordinates along $J_i$ with $o=0$, write its ends as $(-a,0),(b,0)$ with $a,b>0$. For sufficiently large fixed $L$ the quadrilateral obtained by adding $(0,\pm L\delta)$ contains $K_\delta$ for all small $\delta$. Indeed the height of this quadrilateral at every abscissa of $K_\delta$ is at least $L\delta/2$ on each side. Its width is $\sqrt{a^2+L^2\delta^2}+\sqrt{b^2+L^2\delta^2}$. The linear term in the cost is therefore $\delta w(K)\log(|E|/\prod_i q_i)$, strictly negative for proper support. This proves (9). Parallel or coincident segments cause no difficulty.

### 7.3. Exact values on a line for any number of labels

Suppose the $J_i$ are intervals on a line containing a common point $o$, now allowed to be an endpoint. Mark all distinct endpoints and $o$. For each open gap $g$ between consecutive marks let $S_g$ be the indices of the intervals covering the gap, and let $|g|$ be its length. For a flat one has the formula

$$
                         F(T)=\max_p\sum_g |g|\,H_p(X_{S_g}).                     \tag{10}
$$

Here $p$ ranges over the distributions on $E$ and $X_i$ denotes the $i$th letter. For example on two overlapping intervals this is precisely the equality case of (8).

*Upper bound.* At a fixed joint type in power $n$, generate the full tuple of words locally at $o$, with the prescribed coefficients. Send its subtuple for each gap to the next mark going outwards, independently on the two rays. The active sets decrease along a ray. A shared pair indexed by the possible subtuples suffices for a gap, by requiring equality with the computed subtuple at the sending end. At the receiving end output ending letters and send on the remaining ones. This tensor contraction uses only rational local maps. Each gap costs at most $n|g|H_p(X_{S_g})$. Sum over polynomially many types and take limits.

*Lower bound.* Fix a rational joint type, work along its multiples, add the full word at $o$ for free and filter the type there. Let $L$ be the number of full words and $L_g$ the number of possible projected subtuples on $S_g$. All fibers of that projection have size $L/L_g$, by permutation symmetry. At the far end of each gap in the outward direction its subtuple is already readable for free by convexity of each original segment. Add these registers before extending anything.

Write $s$ for the number of gaps, assumed positive. At each step the full word is readable at the previously reached marks and $o$. Send a bin of that word to the next mark using (5), increasing the width of the set of full readers by exactly $|g|$. Use $2s L/L_g$ bins. As in §5, relative to the original type, some assignment has fewer than $L/(2s)$ failed words, where a failure is a collision in a fiber of the given subtuple. Assign independently for each gap and retain at $o$ only the words good for all assignments. At least $L/2$ remain. Every receiver now recovers the full word from its own subtuple and its new bin. It becomes a full reader for subsequent steps. After traversing both rays one obtains a diagonal on all the marks with at least $L/2$ labels. Its coefficients can be corrected at $o$. Therefore

$$
 F(T^{\otimes n})+\sum_g |g|\log(2sL/L_g)
               \ge \left(\sum_g |g|\right)\log(L/2).
$$

Cancel $\log L$ and take the limit, using $\log L_g=nH_p(X_{S_g})+O(\log n)$. This argument needs no sum law for the lower bound. The case of a single mark is immediate. $\square$


## References and attribution

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=46), especially Theorems 3.4 and 7.8, Problem 7.13, the discussion of $T_0$ on p. 46 and Lemmas A.2–A.3.
- [A] OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L738-L790), Corollary 4.1.
- [EU] OpenAI, [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex#L47-L104), Proposition 5.2, the common-label copying construction cited in [A, §4].

The use of the center and the interpolation underlying (5) are existing tools. The proposed additions here are the auxiliary-square upper bound with its strict equality criterion and the conditional-bin lower bound for planar values. The earlier Orchard extraction result for two separate output pairs gives a different test. In particular one cannot infer the value in (4) merely by counting the size of that output.
