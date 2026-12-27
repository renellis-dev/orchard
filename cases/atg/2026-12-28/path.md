# Sharp loss from testing a star by all its cut ranks

**Orchard · Research note L · 28 December 2026 (UTC+8)**<br>
For any star with fixed leaf sizes we exhibit one rational supply, with coefficients zero and one, that maximizes the extra copy exponent among all rational tensors passing every cut test. This also gives the sharp exponent for the two-error arithmetic order. Note G treated arbitrary supplies on three sites and direct sums of independent labels in every order. The latter class can already miss the worst case on four sites. All logarithms are binary.

## 1. The formula and the extremizer

Let $X$ be the product of pairs between a center 0 and $l\ge1$ leaves of sizes $d_i\ge1$. A nonzero rational tensor $Y$ on these sites passes the cut test if

$$
         r_S(Y)\ge\prod_{i\in S}d_i
              \qquad(\varnothing\ne S\subseteq\{1,\ldots,l\}),        \tag{1}
$$

where $r_S$ is the flattening rank. This covers all nontrivial cuts by taking the shore missing 0. Let $W_*(\mathbf d)$ be the supremum over such $Y$ of the common extra copy exponent $e_{\rm ex}(X,Y)=e_{\rm M}(X,Y)$ from note G, Corollary 2. It measures the cost still possible after all rank tests succeed. It does not measure a difference between the two orders.

If all sizes are one then $W_*=0$. Otherwise relabel the leaves so $d_1\le\cdots\le d_l$ and put

$$
                         D_i=\prod_{j=i}^l d_j .
$$

Layer $i$ has $D_i\ge2$ letters, including two different letters $x_i,y_i$. From layer $i$ to $i+1$ allow exactly the pairs

$$
                      (v,w)\quad\text{with}\quad
                         v=x_i\quad\text{or}\quad w=y_{i+1}.         \tag{2}
$$

Let $\Gamma(D)$ be this layered graph. Write $\omega=(z_1,\ldots,z_l)$ for a full path. The first $y_1$ and last $x_l$ need no special role. Define

$$
       Y_*=\sum_{\omega\ \rm path}|z_1\rangle_0
              \bigotimes_{i=1}^{l-1}|z_i,z_{i+1}\rangle_i
                                        \otimes |z_l\rangle_l.       \tag{3}
$$

Each internal site needs just the allowed pairs. The number of nonzero terms is $\sum_i D_i-l+1$. Indeed the prefix consisting entirely of $x$'s can be extended arbitrarily and every other prefix has just one extension. All terms are distinct.

**Theorem 1.** The supremum is a maximum, achieved by (3), and

$$
 \boxed{\quad W_*(\mathbf d)=
       \min_{P\ {\rm on\ paths\ of}\ \Gamma(D)}
                \max_{1\le i\le l}\{\log D_i-H(P_i)\} .\quad}        \tag{4}
$$

Here $P_i$ is the law of $z_i$. This is a finite convex minimization. The order of the leaf sizes and the graph do not depend on a choice of spectral weights. The theorem concerns the leading exponent. It makes no extremal assertion about the exact copy count at a fixed small power.

For example, take three binary leaves. The target ranks at the center and the three leaves are $(8,2,2,2)$. The extremizer has ranks $(8,11,5,2)$ and just 12 terms. Using the same two distinguished letters 0 and 1 in every layer, the paths are

$$
    (a,1,1)\ (0\le a<8),\qquad
    (0,0,c)\ (0\le c<2),\qquad (0,2,1),\ (0,3,1).
$$

The ranks for the leaf masks $1,2,3,4,5,6,7$ (least bit for the first leaf) are $11,5,9,2,12,4,8$. We prove

$$
            0.37214366897<W_*(2,2,2)<0.37214366898,                \tag{5}
$$

whereas the exact worst exponent for direct sums of independent shared-label blocks is less than $0.37054657131$. Thus one cannot replace arbitrary supplies in (4) by that class. The strict difference here means that class can underestimate the loss even with all cut ranks tested.

## 2. Testing arbitrary supply by chains

In this section take any order of the leaves, renumbered $1,\ldots,l$. Write $S_i=\{i,\ldots,l\}$ and $D_i=\prod_{j\ge i}d_j$ in that order. Use $\theta$ in the probability simplex on these cuts, and put $u_j=\sum_{i\le j}\theta_i$. Write $F^\theta$ for the upper quantum functional on this chain. At a pair between 0 and $j$ its log value is $u_j$ times the log size, by the graph formula [VZ, §6.10] or by (1) of note K applied to the pair. Thus

$$
                 \log F^\theta(X)=\sum_i\theta_i\log D_i.
$$

**Lemma 2 (chain formula).** For arbitrary nonzero rational $Y$ the common exponent is

$$
     \max\left(0,\ \max_{\rm orders,\ \theta}
              \Big\{\sum_i\theta_i\log D_i-\log F^\theta(Y)\Big\}\right).   \tag{6}
$$

No cut assumption is needed here. By note K this may be computed from supports in paired frames of a single copy. In particular (6) does not require passing to larger powers in order to define its individual tests.

*First proof.* The ordinary formula is a deduction from established spectral results. We spell this out to distinguish the input from the arithmetic assertion. Put $A=\sum_i\log d_i$. Attach one more party $b$ and give it one leg of a size-$d_i$ pair to each $i$. Tensor these pairs with $Y$ padded at $b$. Contracting all the old leaves independently on the $n$-th power leaves a matrix between 0 and $b$ of maximal possible rank precisely $R_n$ of note G, §3. This is because the contractions are arbitrary matrices from the individual input spaces to the registers now held at $b$.

By [Z, Def. 3.13 and Thm. 3.14], the supremum of $n^{-1}\log R_n$ is the minimum log spectral value of this augmented tensor over extensions of matrix rank at 0 and $b$. These are precisely the points with binary pair price one between the terminals, since any matrix restricts both ways with the identity of its rank. By [Z, Thm. 4.3] such a point is uniquely specified by placing the leaves at $t_i\in[0,1]$ between $0$ and $1$. Sort the leaves in nondecreasing order of $t_i$ and put $t_0=0$. The non-crossing spectral point on this extended path with weights the successive differences, including $1-t_l$ at the last cut, realizes those pair prices [VZ]. Over $\mathbb Q$ use the restriction of the complex point. Hence this is the required point by uniqueness.

On the padded $Y$ the last cut contributes zero entropy. The other projections are exactly those on the old suffixes, since the last factor is one-dimensional. Writing $s=t_l$, its log value for $s>0$ is $s\log F^\theta(Y)$ with $\theta_i=(t_i-t_{i-1})/s$. At $s=0$ it is zero. The added pairs contribute $\sum_i(1-t_i)\log d_i$. Subtracting from $A$ as in note G, (5), gives $s(\sum_i\theta_i\log D_i-\log F^\theta(Y))$. Maximizing also over $s\in[0,1]$ proves (6). Note G, Corollary 2 transfers it to the arithmetic order. $\square$

An alternative finite proof in §§6--7 avoids the geometric extension and uniqueness results. It gives explicit control of the loss for a maximizing tuple of Schur dimensions.

## 3. The least favorable layered graph

Suppose $G$ has $l$ ordered layers of sizes $r_i\ge2$ with arbitrary bipartite edges between consecutive layers and no isolated vertex on either side of any interface. Every vertex lies on a full path. For a probability vector $\theta$ put

$$
          B_\theta(G)=\max_{P\ {\rm on\ paths\ of}\ G}\sum_i\theta_i H(P_i).
$$

**Lemma 3.** For the same layer sizes and all $\theta$,

$$
                       B_\theta(G)\ge B_\theta(\Gamma(r)).          \tag{7}
$$

*Proof.* We first give a dual description for positive $\theta$. Assign a real cost $c_i(v)$ to each letter of each layer and let $L_G(c)$ be the largest total cost on a path. Then

$$
 B_\theta(G)=\min_c
     \left\{L_G(c)+\sum_i\theta_i\log\sum_{v}2^{-c_i(v)/\theta_i}\right\}. \tag{8}
$$

Every choice of costs bounds the left side above by the entropy variational inequality. For equality take maximizing marginals $p_i$. They have full support by mixing in a missing letter with small positive probability, as in note K. For $c_i(v)=-\theta_i\log p_i(v)$ the derivative toward any one path shows its cost is at most $B_\theta(G)$, and the average cost is that value. This proves (8).

Let $T_i(v)$ be the largest cost of a prefix ending at $v$ through layer $i$, and $S_i(v)=T_i(v)-c_i(v)$. Denote the minimum and maximum of $T_i$ by $a_i,b_i$, with $a_0=b_0=0$. Thus

$$
       a_{i-1}\le S_i(v)\le b_{i-1},\qquad
                 \max_v S_i(v)=b_{i-1}.
$$

For $i>1$ this uses that every vertex has a predecessor and every predecessor has a successor. The formula for $i=1$ uses the empty prefix.

On the graph (2) assign costs

$$
  c'_i(x_i)=a_i-a_{i-1},\qquad
  c'_i(y_i)=b_i-b_{i-1},\qquad
  c'_i(v)=b_i-a_{i-1}\quad(v\ne x_i,y_i).                           \tag{9}
$$

Regard each cost as an end value minus a start value. The end value is $b_i$ except at $x_i$, where it is $a_i$. The start value is $a_{i-1}$ except at $y_i$, where it is $b_{i-1}$. For every allowed transition the previous end is at most the next start. Consequently $L_{\Gamma(r)}(c')\le b_l=L_G(c)$.

For each layer increase all the $T_i(v)$ to $b_i$ except for one attaining the minimum, and decrease all the $S_i(v)$ to $a_{i-1}$ except for one attaining the maximum. This only increases the costs, decreasing the sums of exponentials in (8). If the two exceptions are different, these are the costs in (9) up to permutation. If they coincide, split the exceptions between that letter and any other. The two old costs were $a_i-b_{i-1}$ and $b_i-a_{i-1}$. The new ones lie between them and have the same sum. By convexity the sum of their exponentials cannot increase. Thus the objective on $\Gamma(r)$ at $c'$ is at most the one on $G$ at $c$. Minimize over $c$. Weights with zeros follow by continuity. $\square$

The file Chain.lean also verifies a different calculation for the exponential sums, without separating coincident extrema. Set $u=(\ln2)/\theta_i$ and $f(s,t)=\exp(u(s-t))$. For $s\ge a$ and $t\le b$,

$$
 f(s,t)-f(a,t)-f(s,b)+f(a,b)=
          (e^{us}-e^{ua})(e^{-ut}-e^{-ub})\ge0 .
$$

Use $a=a_{i-1}, b=b_i$ and sum over $s=S_i(v),t=T_i(v)$. Relative to the baseline $f(a,b)$ per vertex, the two sums of nonnegative increases dominate their respective largest terms, at $\min T_i$ and $\max S_i$. This gives precisely the sum for (9). The declaration replacement combines this comparison with the maximal-prefix update and the legal-transition inequality. The declaration path_total checks telescoping from those step bounds. The entropy duality, passage to tensors, and asymptotics are separate manuscript arguments.
**Lemma 4.** The quantity

$$
                  \sum_i\theta_i\log r_i-B_\theta(\Gamma(r))        \tag{10}
$$

is nondecreasing in each integer $r_i\ge2$.

*Proof.* In a layer with one extra letter delete a nondistinguished letter. When a path uses that letter, replace it uniformly by any of the remaining letters. Any such replacement is legal. The predecessor, if present, had to be its own $x$, and the successor had to be its own $y$. Other marginals do not change. This stochastic map sends the uniform law to the uniform law. The entropy deficit $\log r-H(p)$ is relative entropy to the uniform law, so cannot increase under this map, by the log-sum inequality. Equivalently, condition on the new letter and apply Jensen to $t\log t$ for the old likelihood ratios under the uniform input. Apply this operation to a minimizing law for the weighted deficits in the larger graph. This proves the assertion. $\square$
## 4. Proof of Theorem 1

Fix an order and weights in (6). First suppose $D_i\ge2$ for every $i$. For $Y$ satisfying (1) the minimal tree representation for this chain has layer sizes $r_i=r_{S_i}(Y)\ge D_i$. In any paired frame of note K, the individual coefficients of the two end cores are nonzero and every internal graph has no isolated vertices. This follows from injectivity of both half maps on every opened edge. By equation (1) of note K and Lemma 3,

$$
 \begin{split}
       \log F^\theta(Y)&\ge B_\theta(\Gamma(r))\\
                        &\ge B_\theta(\Gamma(D)).
 \end{split}
$$

The second inequality follows by including the smaller graph, keeping both marked letters. Thus the expression in braces in (6) is bounded above by (10) with $r=D$. For a fixed position $i$ the product of the last $l-i+1$ leaf sizes is at most the product of that many largest sizes. By Lemma 4, sorting the leaves in increasing size achieves an upper bound simultaneously at all the positions.

If some $D_i=1$, omit the trailing cuts with this property. Their target terms vanish and dropping their nonnegative entropy contributions can only increase the difference. Normalize the retained weights to sum to one if their sum is positive, and retain that sum as a multiplier. Use the preceding bound on the shortened path, grouping the trailing physical sites at its endpoint. In the sorted full path use zero weights on the trailing positions. Every shorter path extends, and the weighted entropy maximum on the shorter layers is unchanged. If the retained weights have sum zero the original difference was nonpositive. This covers also trivial leaves.

Now use the sorted sizes and the tensor (3). Each cut isolating a nonempty set $S$ of leaves separates the two neighboring sites that both record $z_i$ for $i=\min S$. Partition the rows and columns by this common letter. There are $D_i$ nonzero diagonal blocks, since every letter occurs and the entries have no cancellation. Thus the rank is at least $D_i$, which dominates the required product. For a suffix the displayed presentation has just one bond with $D_i$ values, so the rank is exactly $D_i$. Its paired frame with the indicated labels is minimal and has precisely the support (2). Consequently

$$
                \log F^\theta(Y_*)=B_\theta(\Gamma(D))
$$

for **all** weights on the sorted path. The upper bound follows from that frame, and the lower bound follows from (7) in every frame. We have proved

$$
    W_*(\mathbf d)=\max_\theta\min_P
                  \sum_i\theta_i\big(\log D_i-H(P_i)\big).
$$

The positive part is redundant. The objective is affine in $\theta$ and convex in $P$, with both simplices compact. Convex minimax gives (4). $\square$

For completeness the leading bound in note G, Corollary 9, therefore holds for **arbitrary** rational supplies after replacing $W$ there by $W_*$. For the upper bound one may make any selected layer uniform by choosing one path through each letter. Hence $B_\theta(\Gamma(D))\ge\max_i\theta_i\log D_i$. The level-set calculation there gives

$$
    C_l\log b-\log l\le W_*(b,\ldots,b)\le C_l\log b,\qquad
    C_l=\max_{1\le j\le l}
             \frac{j-1}{\sum_{i=1}^j1/(l+1-i)} .
$$

The examples from that corollary give the lower bound. At $l=2$ the graph (2) is the union of two stars with the edge between their centers included in both. Removing the common edge gives the two components in note G, Theorem 6. The common edge can be ignored in the entropy maximization. Indeed mix the two uniform component laws with masses proportional to $(D_1-1)^{\theta_1}$ and $(D_2-1)^{\theta_2}$. In each layer the central vertex then has at least as much probability as any other single vertex. Its information cost is therefore minimal there. In (8), the common edge does not increase the maximum cost for the optimal costs of the disconnected graph. At zero weights use continuity. This is consistent with note G, Theorem 6.

## 5. Scalar recursion and the four-site separation

Let $p_i$ be the probability of $x_i$ and $q_i$ that of $y_i$. Successive layer marginals extend to a law on paths if and only if

$$
                           p_i+q_{i+1}\ge1\quad (i<l).             \tag{11}
$$

Necessity follows from (2). For sufficiency send all mass off $x_i$ to $y_{i+1}$. The mass on $x_i$ fills the remaining demand arbitrarily. Join the pair couplings successively using conditionals. Given $p_i,q_i$ we may distribute the remaining mass uniformly over the other letters, which maximizes each entropy.

To check whether (4) is at most $w$, start with $s=1$. At a layer of size $r$ given that the previous special letter $x$ has mass $s$, take $p$ in $[0,s]$ and put

$$
 \begin{split}
 q&=\max\{1-s,(1-p)/(r-1)\},\\
 D(r,s,p)&=\log r+
      p\log p+q\log q+(1-p-q)\log\frac{1-p-q}{r-2}.
 \end{split}                                                       \tag{12}
$$

Zero masses contribute zero. For $r=2$ omit the last term. The formula distributes mass off $x$ as uniformly as the constraint permits. Its minimum is at $p_0=\min(1/r,s/(r-1))$. This follows by first making $q$ as close to $1/r$ as allowed and then distributing the remaining mass uniformly. The function is convex in $p$ by minimizing a convex entropy deficit over the remaining probabilities subject to linear constraints. If $D(r,s,p_0)>w$, reject. Otherwise pass the largest feasible $p$ to the next layer as the new $s$. This is exact since increasing $s$ only relaxes the next constraint. Reaching the end means acceptance. Equality at the exact boundary need not be determined by numerical bisection.

The file path.py checks the following strict intervals using rational series bounds on logarithms:

$$
 \begin{array}{c|rr}
     \mathbf d &\text{lower endpoint}&\text{upper endpoint}\\ \hline
     (2,2,2)   &0.37214366897&0.37214366898\\
     (2,2,2,2) &0.90493356017&0.90493356019\\
     (3,3,3)   &1.00173871917&1.00173871920\\
     (2,4,8)   &1.93561666660&1.93561666663
 \end{array}
$$

For example at the lower endpoint of (5), evaluate (12) on the increasing branch first at $0.41217740437946$ and then, using this upper bound as $s$, at $0.15731872461$. Both values exceed the proposed bound. Thus any feasible successive $p$'s must be smaller. Even the best last deficit with $s=0.15731872461$ is too large. At the upper endpoint choose $0.4121774043837$ and $0.15731872466$ and then the last minimizing $p_0$. All three deficits are strictly smaller. The other certificates have exactly this form.

**Proposition 5.** For three binary leaves, the worst exponent among the direct sums in note G, §6 is exactly the worst three-site exponent for leaf sizes 4 and 2, strictly between $0.37054657130$ and $0.37054657131$.

*Proof.* Use the finite reduction of note G, Theorem 8. In any order the suffix ranks required are $8,4,2$. For $m$ blocks one entry per column has size $\max(1,D_i-m+1)$, all others have size one. The objective at increments $\Delta_i\ge0$, $\sum\Delta_i\le1$, is bounded above for every block law $\pi$ by

$$
      \sum_i\Delta_i\Big(\log D_i-\sum_j\pi_j\log v_{ji}\Big)-H(\pi), \tag{13}
$$

by the entropy variational inequality for the sum in note G, (12). A single block costs zero. For $m\ge8$ the sum of the block values is at least 8. For $3\le m\le7$ put mass $1/2,1/2,2/5,1/6,1/7$ respectively on the block selected in the first column, and distribute the remainder equally. For the other two columns use the smallest block probability in (13). Substitution bounds the maximum by less than $0.37$ in every case. The interval checks are in path.py.

With two blocks put $p=\log 6/\log 21$ on the one with the pair of size seven and $1-p$ on the other. Here $p>1/2$. The first two parentheses in (13) are at most $3-p\log7=2-(1-p)\log3$, and the third is 1, smaller than that value. This gives exactly the upper bound $2-(1-p)\log3-h_2(p)$ in note G, Theorem 6. Choose different blocks on the first two links, with sizes seven and three. Set $\Delta_3=0$ and take the first two increments to sum to one in the optimizing ratio of that theorem. This realizes equality, proving the proposition. $\square$

Together with (5), this separates the two supply classes. The exponent difference is a statement about the best possible tests on **all** input tensors, not about the runtime of the scalar recursion. The seven ranks in §1 were recomputed over the rationals. The integer path-cost checks in path.py include negative costs and tied extrema. They are finite diagnostics rather than evidence for extrapolation.
## 6. A direct rank construction for the chain formula

This section and the next give a second proof of Lemma 2. We use Specht dimensions at one power and elementary operations over $\mathbb Q$. The construction also gives a finite realization with polynomial losses before taking limits. It does not use the formula for a single paired frame or the geometric determination of segment prices. Nothing in §§3--5 depends on choosing this proof over the first proof of Lemma 2.

### 6.1. Expanding an irreducible input

Let $A,W$ be nonzero finite dimensional rational spaces of dimensions $d,R$ and $\mathcal M\subseteq\operatorname{Hom}(A,W)$ a linear space. Write $\mathcal M U$ for the span of all its images of $U$. Suppose $\mathcal M A=W$ and a group acts on both spaces, preserving $\mathcal M$ under the induced action, with $A$ irreducible. Then

$$
                     \dim\mathcal M U\ge(R/d)\dim U                 \tag{14}
$$

for every $U\subseteq A$. Indeed $R\dim U-d\dim\mathcal M U$ is supermodular since the image operation preserves sums and the image of an intersection lies in the intersection of images. A maximizer of largest dimension is invariant by summing with any translate, and the value at both 0 and $A$ is zero. This proves (14).

**Lemma 6.** Under (14), for any $q\ge1$ there are $b$ columns of $q$ maps from $\mathcal M$ such that the resulting block map $A^b\to W^q$ is onto, where one may take

$$
        b=\left\lceil Rq/d\right\rceil
                         (1+\lceil\log(Rq)\rceil).                  \tag{15}
$$

*Proof.* Let $p=\lceil Rq/d\rceil$ and $\mathcal N$ be the space of all $q$-by-$p$ block matrices with independent entries from $\mathcal M$. For $U\subset A^p$ let $V$ span its coordinate projections in $A$. Then $\dim U\le p\dim V$ and $\mathcal N U=(\mathcal M V)^q$. Hence $\dim\mathcal N U\ge(c/a)\dim U$ with $a=pd\ge c=qR$.

Suppose the span already obtained in $W^q$ has dimension $w$. Choose a member of $\mathcal N$ of maximal rank $r$ modulo this span, with kernel $K$ modulo it. Every member sends $K$ into the old span plus the chosen image. To see this, choose bases for the quotient map realizing a leading $r$-by-$r$ identity with the rest zero. Add a variable times any other member modulo the old span. The minors of size $r+1$ vanish identically over the infinite field. Those extending the identity block have linear coefficients the remaining lower right entries, which must therefore vanish. The assertion is automatic at full rank. It follows that

$$
                  c(1-r/a)\le w+r,\qquad
                  r\ge(c-w)/(1+c/a)\ge(c-w)/2 .
$$

Each batch of $p$ columns thus at least halves the codimension. The number of batches in (15) suffices. $\square$

### 6.2. The finite statement

Fix an order, a tensor $Y$, strictly positive weights $\theta_1,\ldots,\theta_l$ summing to one, and a power $n$. On the suffix $S_i$ use the central projections of note A. Choose a tuple $\lambda$ present at $n$ maximizing

$$
              M_n=\sum_i\theta_i\log d_i',\qquad
                     d_i'=\dim[\lambda_i],\qquad d_{l+1}'=1 .
$$

The primes distinguish these dimensions from the leaf sizes of $X$. Put $u_i=\sum_{j\le i}\theta_j$.

**Theorem 7.** There exist positive integers $b_i,q_i$ and local rational maps on the leaves

$$
               V_i^{\otimes n}\otimes\mathbb Q^{b_i}
                                \longrightarrow\mathbb Q^{q_i}
$$

such that, on adjoining to $Y^{\otimes n}$ a pair of size $b_i$ between the center and each leaf, the resulting center flattening has rank at least $\tfrac12\prod_i q_i$. Here $V_i$ is the original input space at leaf $i$. Moreover

$$
       \frac{b_i}{q_i}\le H_i\frac{d'_{i+1}}{d'_i},\qquad
       \sum_i u_i\log(q_i/b_i)\ge M_n-O(\log(n+1)),                 \tag{16}
$$

where the $H_i$ are bounded by polynomials in $n$ for fixed format and fixed positive weights. This is a statement about ranks and dimensions. No bit height of the rational maps is asserted.

We specify all loss allowances. Take $P=P(n)\ge2$ a polynomial such that on each suffix the total dimension of all isotypic spaces with Specht dimension at most any $z>0$ is at most $Pz$. The number of partitions of bounded length and the Schur--Weyl multiplicities are polynomially bounded as recorded in note A. We may take $P=2(n+1)^{m+m^2}$ for $m$ the product of the input dimensions.

Set $q_l=d_l'$, $b_l=H_l=1$. Define the allowances in descending order. Once $H_t,\ldots,H_l$ are specified set

$$
                 B_t=4l^2P\prod_{j=t}^l H_j .
$$

For $i=l-1,\ldots,1$ put

$$
 \begin{aligned}
     K_i &=\prod_{t=i+2}^l B_t^{\theta_t/\theta_{i+1}},
        &q_i&=\left\lceil d_i'/d'_{i+1}\right\rceil,\\
     N_i&=\lceil P K_i d'_{i+1}\rceil,
        &b_i&=\left\lceil N_i q_i/d_i'\right\rceil
                                   (1+\lceil\log(N_i q_i)\rceil),\\
     H_i&=(P K_i+2)(1+\lceil\log(N_i q_i)\rceil).
 \end{aligned}                                                     \tag{17}
$$

An unused $B_1$ may be omitted. These are well founded. From the ceiling inequalities and $1/q_i\le d'_{i+1}/d'_i$ we get the first bound in (16). Every Specht dimension here is at most $m^n$. By descending induction $K_i,H_i,B_i$ grow at most polynomially: the powers $\theta_t/\theta_{i+1}$ are fixed and the logarithms in (17) are $O(n+\log(n+1))$. Subtract $\sum_i u_i\log H_i$ in the first bound of (16) and telescope to obtain the second.

### 6.3. Keeping one desired tuple without applying joint leaf maps

Let $G=\mathfrak S_n$ act on the copies. An invariant tensor with a center and a suffix can be regarded as an equivariant map from the dual center to that suffix. Use an irreducible invariant subspace $A_i$ of the suffix $S_i$, of type $\lambda_i$, such that the projection to the remaining desired types is nonzero on $A_i$. The local subspaces reached in the proof will always have this additional property:

Every completion by suffix types actually present on $A_i$ also occurs in the original $Y^{\otimes n}$ with the preceding types $\lambda_1,\ldots,\lambda_{i-1}$.

Here a completion means a nonzero simultaneous projection on some vector in $A_i$ for $S_{i+1},\ldots,S_l$. At $i=1$ take the row space of the original center flattening. It is invariant, so its projection to type $\lambda_1$ is contained in it. Some irreducible summand there has the required nonvanishing. All these choices are rational by the split Specht theory of the symmetric group in characteristic zero.

We claim that the fixed sizes in (17) allow the rows $A_i$ with the added pairs at positions $j\ge i$ to give rank at least

$$
             \left(1-\frac{l-i}{4l}\right) Q_i,
                       \qquad Q_i=\prod_{j=i}^l q_j .               \tag{18}
$$

The added pairs make the initial space of available rows $A_i\otimes\bigotimes_{j\ge i}\mathbb Q^{b_j}$, with independent center indices for the added letters. For $i=l$ choose a rational map from the last leaf onto $d_l'$ letters that is invertible on $A_l$.

For the induction, write the inclusion of $A_i$ into the remaining leaf tensor product as a linear map $T$. On its values split

$$
                       T=T_{\rm low}+T_{\rm high}
$$

at suffix $S_{i+1}$, keeping in the first term the isotypes of Specht dimension at most $K_i d'_{i+1}$. **This is only a decomposition for the proof.** No actual joint projection on the leaves is required. The low term is equivariant and nonzero since it retains the desired tuple.

Contract the site $i$ of $T_{\rm low}$ by arbitrary linear forms, obtaining a space $\mathcal M$ of maps from $A_i$ to the next suffix. Let $W$ span their images. Then $0<\dim W\le N_i$ and the actions preserve $\mathcal M$ and $W$. Apply Lemma 6 with $d=d_i'$ and $q=q_i$. The number of columns in (17) is sufficient, padding by zeros if needed. The chosen block entries are contractions at **one** site, hence specify one local map from that site and its $b_i$ letters to $q_i$ output letters. For $T_{\rm low}$ the resulting row space is exactly $\mathbb Q^{q_i}\otimes W$ before the later leaf maps.

Inside $W$ choose a summand $A_{i+1}$ of type $\lambda_{i+1}$ on which the remaining desired projection is nonzero. Indeed $W$ is invariant, the desired projection survives in $T_{\rm low}$, and contraction at $i$ commutes with all the later projections. These same facts verify the additional property at $i+1$: a nonzero completion on this summand is nonzero on the $\lambda_{i+1}$ projection of $W$, hence on some contraction of the $\lambda_{i+1}$ projection of $T$ with these later types. The low cutoff acts as the identity there. By induction apply the later maps for $A_{i+1}$. The low term gives at least $q_i$ times the bound in (18) at $i+1$.

It remains to bound cancellation from the high term under **the same maps**. In any nonzero completion in this term the next dimension exceeds $K_i d'_{i+1}$. Some later $t\ge i+2$ must then have dimension below $d_t'/B_t$. Otherwise the weighted log sum would strictly exceed $M_n$ by (17), using the additional property. If there is no such later position the high term is zero. Resolve the high term into the commuting projections and assign each component to one offending $t$. Grouping by $t$ gives at most $l$ terms whose ranks at their designated suffix cuts are at most $P d_t'/B_t$. This bounds the whole group since the **union** of the small isotypic spaces at that cut has this dimension bound.

For the term at $t$, adding the pairs and mapping the leaves yields final center rank at most

$$
       \frac{P d_t'}{B_t}
             \left(\prod_{j=t}^l b_j\right)
             \left(\prod_{j=i}^{t-1} q_j\right)
        \ \le\ Q_i\frac{P}{B_t}\prod_{j=t}^l H_j
        \ =\ \frac{Q_i}{4l^2}.                                      \tag{19}
$$

Indeed the pairs with $j\ge t$ cross that cut. Moving the earlier outputs to the suffix side costs at most their product dimension. The rest is telescoping (16). Summing (19) loses at most $Q_i/(4l)$ in rank. The rank inequality for a difference proves (18) for $T$ itself. At $i=1$ the selected rows were a subspace of the actual rows. This proves Theorem 7. $\square$

## 7. Consequence for every ordinary spectral point

For an ordinary spectral point $\phi$ on rational tensors put $t_j=\log\phi(\mathrm{EPR}_{0j}(2))$. These belong to $[0,1]$. A pair of size $m$ has log value $t_j\log m$ by comparison with powers of two. Order the leaves by nondecreasing $t_j$ and put $t_0=0$. We claim for $s=t_l>0$ that

$$
                 \log\phi(Y)\ \ge\ s\log F^\theta(Y),
                  \qquad \theta_i=(t_i-t_{i-1})/s.                \tag{20}
$$

First take any strictly positive auxiliary weights $\eta_i$ adding to one and apply Theorem 7 with $\eta$ in place of $\theta$. Use note G, Lemma 4, with density at least $1/2$ to convert the resulting tensor to a star of output sizes $q_i$ using a bounded number of copies depending only on $l$. Indeed its center map is unrestricted and a stack of the changed row spaces spans all leaf coordinates. Evaluation by $\phi$ gives

$$
      n\log\phi(Y)\ \ge\
           \sum_i t_i\log(q_i/b_i)-O_l(1)
       \ \ge\ s\sum_i\theta_i\log d_i'-O_\eta(\log(n+1)).
$$

The second inequality uses the first inequality of (16), so it remains valid with the prices $t_i$ even though the maximizing tuple was chosen using $\eta$. Replacing $\theta$ by $\eta$ in the sum costs at most $n\log m\,\|\theta-\eta\|_1$. Here $m$ is the product of the input dimensions.

For the maximizing tuple at $\eta$, $M_n/n\to\log F^\eta(Y)$. For the upper bound use $d_\lambda\le2^{nH(\lambda/n)}$. For the lower, split the power into polynomially many Schur components. By [VZ, Thm. 6.8] their spectral values are bounded by their weighted products of cut ranks, hence by $2^{M_n}$ times a polynomial. Use subadditivity and multiplicativity. Divide by $n$, let $n$ tend to infinity at fixed $\eta$, and then take $\eta\to\theta$ by continuity. This proves (20), including ties in the prices.

At $s=0$ the star has value one. Otherwise (20) bounds the log ratio at $\phi$ by $s$ times the expression in braces in (6). Each chain functional itself is an ordinary spectral point and gives the corresponding ratio. Strassen duality for the nonnegative copy exponent, as in note A, §5, proves (6). This second proof uses neither the extension of price systems nor boundary uniqueness. Note G transfers the result to the two-error arithmetic exponent. $\square$

## 8. References and boundaries

- [Z] Huanyi Zhou, [Asymptotic Spectral Geometry and the Complexity of Tensors](https://arxiv.org/pdf/2611.38525v3#page=55), Theorem 3.14 attributing the extension theorem to OpenAI, and [Theorem 4.3](https://arxiv.org/pdf/2611.38525v3#page=65) for segment prices.
- [VZ] Péter Vrana and Jeroen Zuiddam, [The asymptotic spectrum of tensors is connected](https://arxiv.org/pdf/2611.34664#page=49), §6.
- [Gla] Mark Gladden, [Congruence precision and entropy loss on a tree of tensor cuts](https://hexagonmath.org/pdf/2612.07171v1#page=11), Proposition 4.1. Note K gives the minimax step and an alternative complex proof.
- [ALP] Josh Alman, Baitian Li and Kevin Pratt, [The edge of the asymptotic spectrum of tensors](https://arxiv.org/pdf/2604.01386#page=45), §§5--6 on expanding matrix spaces and compression.
- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), Question 4.13. The solution for star targets in note G and the sharp worst-case calculation here do not address arbitrary targets.

The statements in this note are manuscript proofs, with a formal check of the cost comparison indicated in §3. The program path.py verifies the displayed strict numerical intervals, individual ranks and finite cases of the cost comparison. It does not certify the representation-theoretic induction or the spectral inputs.
