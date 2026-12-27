# A stronger lower bound for the four-site square test

**Orchard · Research note F · 28 December 2026 (UTC+8)**<br>
Proposed partial answer for the explicit example in Eto's Problem 7.13, Remark 7.14 and Figure 7. All logarithms in this note are binary. Write $F$ for the value in [E] divided by $\ln 2$.

## 1. Statement

Use the four sites in order $a,a',b,b'$ with $a=(-1,0)$, $a'=(1,0)$, $b=(0,-1)$, $b'=(0,1)$. Write $X_q=\sum_{i,j}|i,i,j,j\rangle$, with $q$ letters of each kind. Consider

$$
                        W'_2=X_2+2|0101\rangle+2|1010\rangle .
$$

This is the tensor in [E, p. 46], equivalent to the sum of the two adjacent pairings by flipping both second readers. It is unrelated to the ordinary three-party single-excitation tensor denoted $W$ in note E. Eto gives $2\sqrt2\le F(W'_2)\le4$ for all flats, and equality to $4$ for modular flats. The question of equality for all flats is open in that reference.

**Theorem 1.** Every flat satisfies

$$
 F(W'_2)\ \ge\
 \frac15\log_2\left(\frac{99912^4}{4954055658254640}\right)
       \ >\ 2.85918997498\ >\ 2\sqrt2 .                             \tag{1}
$$

The lower bound holds with arbitrary nonzero rational coefficients on the four entries of $X_2$ and arbitrary rational coefficients, including zero, at the two other displayed entries. No modularity or homogeneity assumption is made. The direct argument uses the sum law at a specific step. Theorem 5 in §7 extends (1) to **all preflats** for $W'_2$ and, more generally, under two invertibility hypotheses.

A short proof without any large enumeration gives $F(W'_2)\ge2\log_2(8/3)>2\sqrt2$. A two-bit calculation improves this to $\log_2(36/5)$. The ten-bit bound (1) also admits the preflat extension in Theorem 5. **Theorems 7 and 9 improve the lower bound to $2.90225569288$ using the numbers of distinct adjacent pairs.** For flats, §8 can be read immediately after §3. For preflats under the invertibility hypotheses, §9 uses §§7 and 8. Whether the exact value is $4$ remains open here.

## 2. Arbitrary sparse tensors at the four vertices

Let $V$ be any nonzero rational tensor whose first two alphabets have size $m$ each and whose last two alphabets have size $n$ each. The entries need not be on equality constraints. Put $L=|\operatorname{supp} V|$, $D=\log(mn)$ and $\ell(s)=\sqrt{(1-s)^2+s^2}$.

**Lemma 2.** For every preflat and every $0\le s\le1/2$,

$$
              F(V)\le4s\log L+2(\ell(s)-s)D .                       \tag{2}
$$

In particular if $D>0$ and $\log L\le D-\delta$ with $\delta>0$, then

$$
                           F(V)\le2D-\frac{3\delta^2}{2D}.           \tag{3}
$$

*Proof.* On the auxiliary square $K_s=\{(\pm s,\pm s)\}$ share a label specifying one nonzero entry. This costs $4s\log L$ by the mean-width law [E, Thm. 3.4]. At one auxiliary site apply its coefficient. Each of the four coordinate indices is readable on this entire auxiliary square. Copy the first index to the first outer vertex and do the same for the other three indices, each time retaining the original label on all auxiliary sites. Erase it afterwards by all-ones functionals. The operation costs at most the width increment times the logarithm of the individual alphabet size by the common-label copying lemma [A, Cor. 4.1], proved for preflats in note C, §2. Adding one outer vertex replaces a side of length $2s$ by two sides of length $\ell(s)$ in the perimeter. Thus each width increment is $\ell(s)-s$. Adding the four costs proves (2). This step copies four different functions and does not assume equality of any two of the outer letters.

For $0\le s\le1/2$, $\ell(s)\le1-s+s^2$, by squaring. Substitute in (2) to get $F(V)\le2D-4s\delta+2Ds^2$. Taking $s=\delta/(2D)\le1/2$ gives (3). $\square$

The logarithmic deficit in (3) will be linear in the tensor power even though the restricted tensor can still contain exponentially many incorrect entries. Merely ignoring a small fraction of entries would not constitute an exact tensor restriction.

## 3. The collision reduction

Let $U$ have any of the allowed coefficients of Theorem 1. Look at the support of $U^{\otimes k}$ as quadruples of words $(x,x',y,y')$. It is contained in

$$
                     x-y=x'-y'                                      \tag{4}
$$

over the integers, coordinate by coordinate. All terms with $x=x'$ and $y=y'$ are present. The other terms have both $x\ne x'$ and $y\ne y'$.

**Proposition 3.** Suppose for arbitrarily large $k$ there are nonempty binary word sets $A,B$ of length $k$, with $D_k=\log(|A||B|)=rk+o(k)$, $r>0$, such that the number of ordered collisions

$$
 C(A,B)=|\{(x,y),(x',y')\in A\times B:
                (x,y)\ne(x',y'),\ x-y=x'-y'\}|
$$

is at most $2^{(r-\epsilon)k}$ for a fixed $\epsilon>0$. Then $F(U)\ge2r$ for every flat.

*Proof.* Keep $A$ at the first two vertices and $B$ at the other two, giving an exact restriction $P$ of $U^{\otimes k}$. Write $P=T+V$, with $T$ the full double diagonal and $V$ the off-diagonal remainder. Here $T$ can have varying nonzero coefficients. By free copying of the two repeated letters to the origin and coefficient normalization there, $F(T)=2D_k$ [E, Thm. 7.8, with the same proof for unequal alphabets]. If $V=0$ the conclusion at this power follows directly.

Otherwise $\log|\operatorname{supp}V|\le D_k-\epsilon k/2$ for large $k$. Since $D_k\le2k$, (3) gives $F(V)\le2D_k-3\epsilon^2 k/16$. Apply the sum law of [E, Def. 3.1] just once to $T=P+(-V)$,

$$
       2D_k \le \max\{F(P),F(V)\}+2\sqrt2 .                          \tag{5}
$$

The additive constant is the value of a shared binary label on the four outer vertices. For all sufficiently large $k$ the maximum has to be attained by $F(P)$. Thus $k F(U)\ge F(P)\ge2D_k-2\sqrt2$. Division by $k$ proves the claim. $\square$

A simple choice of random sets already improves the two-point bound. Keep each binary word independently in $A$ and in $B$ with probability $2^{(r/2-1)k}$ for $0<r<\log(8/3)$. The expected size of each set is $2^{rk/2}$, and its variance is at most its mean. There are $6^k-4^k$ nontrivial collisions in the full cube since six choices per coordinate satisfy (4) and four are diagonal. Each nontrivial collision uses two distinct words on each side. The expected number retained is therefore at most

$$
                 6^k\,2^{(2r-4)k}=2^{(2r-\log(8/3))k}.
$$

Chebyshev's inequality for the sizes and Markov's inequality for the count give the hypothesis of Proposition 3, taking any $0<\epsilon<\log(8/3)-r$. Let $r$ tend up to $\log(8/3)$. For a purely integer check of the strict improvement, $99/70>\sqrt2$ and $8^{70}>2^{99}3^{70}$.

## 4. A weighted bound

For independent random binary words $X,Y$ of length $d$, let $p,q$ be their distributions and define

$$
  C(p,q)=\sum_z \left(\sum_{x-y=z}p_xq_y\right)^2,
  \qquad H_2(X-Y)=-\log C(p,q).
$$

Here $H_2$ means the order-two Renyi entropy, also called collision entropy. It is not binary Shannon entropy. Flipping all bits of $Y$ replaces the difference by a sum followed by translation.

**Theorem 4.** For every $d,p,q$ and every flat,

$$
                           F(U)\ge\frac{2}{d}H_2(X-Y).              \tag{6}
$$

*Proof.* Put $c=H_2(X-Y)$, $c_1=-\log\sum p_x^2$, $c_2=-\log\sum q_y^2$. The diagonal terms in the expanded collision sum imply $c\le c_1+c_2$. If $c=0$ the bound is immediate. Otherwise fix $0<r<c$ and choose $a,b\ge0$ with $a+b=r$, $a<c_1$, $b<c_2$ whenever the corresponding $c_i$ is positive, using zero for a vanishing $c_i$. For instance split $r$ proportionally to $c_1,c_2$.

At block power $h$ draw $\lfloor2^{ha}\rfloor$ words independently from $p^{\otimes h}$ and $\lfloor2^{hb}\rfloor$ independently from $q^{\otimes h}$. The expected number of equal pairs in the first list is at most $2^{(2a-c_1)h}$, negligible compared with its size if $a>0$. When $a=0$ there is only one word. The second list has the same property. Discard duplicates. With probability tending to one at least half of each list remains.

The expected number of collisions with distinct row positions and distinct column positions, before any deletion, is at most $2^{(2r-c)h}$ by independence and the product law for the difference distribution. Every nontrivial collision after deletion had distinct positions on each side. Thus with probability tending to one we have at most $2^{(r-\epsilon)h}$ such collisions for $\epsilon=(c-r)/2$. Choose a realization meeting all three bounds. Apply Proposition 3 with length $k=dh$ and rate $r/d$, then let $r$ approach $c$. $\square$

The use of collision entropy here makes no demand for a uniquely decodable code. Requiring zero collisions is a different mathematical problem. The elementary bound $H_2(X-Y)\le H(X-Y)\le 3d/2$ for independent binary inputs [AP, §I] shows that this method alone cannot certify more than $3$ by (6). This is a limitation on the certificate, not an upper bound on $F(U)$.
## 5. Two explicit certificates

On two bits in order $00,01,10,11$ take integer weights $(2,1,1,2)$ and $(1,2,2,1)$, dividing each vector by six. The unnormalized difference counts, indexed by $\{-1,0,1\}^2$, are

$$
                          \begin{pmatrix}
                              2&5&2\\
                              5&8&5\\
                              2&5&2
                           \end{pmatrix}.
$$

Their squared sum is $180$, so $C(p,q)=180/6^4=5/36$. This proves the second bound from §1.

For the ten-bit certificate number the positions from 0 to 9. Arrange positions 0 through 8 as a three-by-three square in row-major order. For distinct positions let $\sigma_{ij}=1$ if one is position 9 or if the two are in a common row or column. Otherwise let $\sigma_{ij}=-1$. Define

$$
  s(x)=\sum_{0\le i<j\le9}\sigma_{ij}(-1)^{x_i+x_j}.
$$

Use the following weights and their reflections. The second row is the number of words with each score.

$$
 \begin{array}{c|rrrrrrrr}
   s&-15&-9&-7&-1&1&7&9&15\\ \hline
   \#&12&140&180&180&180&180&140&12\\
   v(s)&264&0&0&0&103&223&234&442
 \end{array}
$$

Set $p_x=v(s(x))/99912$, $q_x=v(-s(x))/99912$. The two weight sums are $99912$. Enumeration gives

$$
     \sum_{z\in\{-1,0,1\}^{10}}
         \left(\sum_{x-y=z}v(s(x))v(-s(y))\right)^2
                          =4954055658254640 .
$$

Here is a reproducible procedure for the integer sum, independent of numerical optimization. Set $b(x)=\sum_{i=0}^9 3^i x_i$. Initialize $3^{10}$ zero counters indexed from zero. For all $0\le x,y<1024$, read $x_i,y_i$ as their bits, and add $v(s(x))v(-s(y))$ to counter $(3^{10}-1)/2+b(x)-b(y)$. The index is exactly the ternary encoding of $1+x_i-y_i$ at each position. Sum the squared counters. The included collision.py repeats this computation with disjoint positive- and negative-coordinate masks as a separate check. Integer logarithm enclosures give

$$
  2.85918997498884589
    <\tfrac15\log_2(99912^4/4954055658254640)
    <2.85918997498884590 .
$$

For a shorter integer check one can verify

$$
                 99912^{4000}>2^{14295}\cdot4954055658254640^{1000}.
$$

This gives the weaker bound $>2.859$. Substitution into (6) proves Theorem 1. The score and weights were chosen through numerical exploration. The calculation needs no assertion that they are optimal.

## 6. Scope and a general support condition

The same proof works whenever the support is contained in the collision relation of a map $b:I\times J\to Z$ that is injective in each argument separately. Assume all $(i,i,j,j)$ occur and that $U_{ii'jj'}\ne0$ implies $b(i,j)=b(i',j')$. For independent $I$- and $J$-words of length $d$, apply $b$ coordinatewise. Then

$$
                   F(U)\ge \frac{2}{d}H_2\!\left(b^{\times d}(X,Y)\right).
$$

Indeed equal output words and equal inputs on one side force equal inputs on the other, so the two-list count in §4 is unchanged. One may take $b$ to be the actual integer difference for arbitrary finite subsets of an abelian group. The limiting upper bound $3$ for the certificate discussed above was specific to the binary case.

The sum law is used on the original four sites in (5), never on a set enlarged by the auxiliary vertices. No exact restriction erasing all collisions is claimed. This argument alone gives neither the full square conjecture nor an extension to preflats.


## 7. Extension to preflats for the actual square-test example

There is a way to recover (1) even without assuming the sum law on the input functional. This extension uses more of the CAT(0) theory in [A]. We state the extra hypothesis on the tensor explicitly.

**Theorem 5.** Suppose $U$ has the support and coefficient conditions of Theorem 1, and both flattenings with one $a$-site and one $b$-site on each side are invertible. Then every preflat satisfies (1) with $U$ in place of $W'_2$. In particular this holds for $W'_2$ itself, as well as every integral $U\equiv X_2\bmod 2$ supported on these six positions.

For $W'_2$ both flattenings have determinant of absolute value $3$, consisting up to permutations of two singleton blocks and $\left(\begin{smallmatrix}1&2\\2&1\end{smallmatrix}\right)$. The congruence condition in the last assertion makes both determinants odd. We do not require a congruence in the proof.

Here is the strategy. We first express the values of a preflat on the rational plane as averages of ordinary log spectral values. In each component, collinear marked points still occur in order on a geodesic, but a component may contract whole sets of points. For noncollapsed crossings we use a short segment in place of the inner square. For a collapsed neighborhood the two invertible flattenings suffice. Just averaging an inequality involving a maximum, such as (5), would not work.

### 7.1. A decomposition on the rational plane

**Lemma 6.** On all finite rational placements of nonzero rational tensors, a preflat $F$ is the expectation of systems $H$ of log spectral values. Almost every system is realized on a map $z:\mathbb Q^2\to Z$ into a complete geodesic CAT(0) spectral space. The map preserves betweenness, allowing collapse, and is continuous at every point of its rational domain. In particular

$$
         \mathbb E H(T;y)=F(T;y),\qquad
         \mathbb E d(z(x),z(y))=|x-y| .                             \tag{7}
$$

No scale common to all the components is asserted.

*Proof.* First fix a finite set $I$ of at least two positions, with width $w_I>0$. On nonzero tensors with a leg at each such position, $F/w_I$ lies in the closed convex hull of the vectors $(\log\phi(T))_T$ of ordinary spectral points $\phi$. Otherwise a finite list of coordinates strictly separates it from that hull. As the ordinary values are uniformly bounded at each coordinate one can approximate the coefficients by rationals and clear denominators. Use the binary full diagonal, of normalized log value 1 on both sides, to absorb a rational separating threshold. Separating positive and negative coefficients and using tensor products then gives two nonzero tensors $A_0,B_0$ with $F(A_0)>F(B_0)$ but $\phi(A_0)\le\phi(B_0)$ at every ordinary point. Strassen duality gives $A_0\lesssim B_0$, contrary to preflat monotonicity for asymptotic restriction [E, §3.3]. Use the unit for an empty product. Compactness gives a probability measure with these barycentric coordinates, for example by taking a limit of finite convex combinations. This proof needs only additivity of $F$ on tensor products.

To obtain one simultaneous measure, exhaust the rational plane by increasing finite $I_j$, starting with at least two distinct points. Use trivial legs and group all factors at coincident sites. Take $\alpha_j=2^{-j}/w_{I_j}$ for $j\ge1$. For the representation on $I_N$ just constructed, put $h=\log\phi$ and

$$
        b_N(h)=\sum_{j=1}^N\alpha_j h(D_{I_j}(2))>0 .
$$

The last term is positive because $h(D_{I_N}(2))=1$. Use the rescaled system $H=h/b_N(h)$, weighting the measure by $w_{I_N}b_N(h)$ before pushing it forward. The resulting measure has mass $1-2^{-N}$ by the mean-width law for preflats. Add the missing mass at the zero system. Its expectation on every placement within $I_N$ is exactly $F$. Coordinates outside $I_N$ can temporarily be set to zero.

For a placement in $I_j$, every rescaled coordinate is bounded by $\log(\operatorname{rank} T)/\alpha_j$ using ordinary tensor rank and the diagonal on $I_j$. Hence these measures have a weakly convergent subsequence on a countable product of compact intervals. Each finite restriction in the limit is still a log spectral functional of some scale, including zero. Indeed restriction to a subset preserves this property [A, §3], and at scale $s$ the values are $s\log\psi$ for a point in a compact spectrum, with $s$ bounded by the diagonal coordinate. For each fixed $j$ this is a closed condition satisfied for every $N\ge j$. Compatibility of the countably many finite restrictions holds on a set of full measure. The wire pseudometric quotient identifies coincident images without changing any values by the transport bound [A, §3]. This gives a spectral space, which has a complete geodesic spectral extension satisfying the CAT(0) inequality [A, §3]. The zero system uses a single point. Expectations are unchanged by convergence of the bounded coordinates.

For each rational collinear triple in order the triangle inequality is an equality in expectation, hence almost surely an equality. Intersect these countably many events. In a uniquely geodesic space this is betweenness, including zero distances. Finally fix a rational $x$ and the squares centered there with half-sides $2^{-j}$. The expectations of the distances to all their corners are summable by (7). Almost surely those distances tend to zero. Every rational point of a square lies on a segment between two rational boundary points on opposite edges. Applying betweenness twice and convexity of distance bounds its image distance to $z(x)$ by the maximum at the four corners. This proves continuity at $x$, and countability gives the simultaneous assertion. $\square$

### 7.2. The short-segment test

Fix a component as in Lemma 6. Write $A,A',B,B'$ for the four images and $o=z(0)$, so that $o\in[A,A']\cap[B,B']$. Let

$$
                       \tau=d(A,A')+d(B,B').
$$

For every $r$ strictly below the ten-bit value $-\log C(p,q)/10$, with $r>0$, the selection in §4 can be balanced. Indeed the score distributions in §5 have equal individual collision entropies, so we can take equal list exponents. We obtain restricted alphabets of log sizes $rk/2+o(k)$ each with at most $2^{(r-\epsilon)k}$ off-diagonal terms for fixed $\epsilon>0$. Here $r<2$. Our goal in this component is

$$
                         H(U;A,A',B,B')\ge (r/2)\tau .               \tag{8}
$$

The full double diagonal part after selection has value $(r/2)k\tau+o(k)$ because either label copies to $o$ for free. On a geodesic segment the three-point label costs exactly the length, by the tree upper bound and the endpoint lower bound. The sum law at a fixed finite placement has finite additive constant in each component [A, §3].

Parametrize the segment $[A,A']$ by arclength $\gamma$ with $\gamma(t)=o$, assuming $o$ is an interior point. Put

$$
             f(u)=d(\gamma(u),B)+d(\gamma(u),B') .
$$

This function is convex and $f(t)=d(B,B')$. For the two auxiliary points $\gamma(t-h),\gamma(t+h)$ let $s=2h>0$. Their shared binary cost is $s$. As in Lemma 2 a shared joint index for the off-diagonal terms can be extended to each original site. The increments at $A$ and $A'$ sum to $d(A,A')-s$. For the other two use the triangle upper bound $2\delta(X,Y,Z)\le d(X,Y)+d(Y,Z)+d(Z,X)$ on shared labels [A, §4]. Their increments sum to at most

$$
                d(B,B')-s+\tfrac12(f(t-h)+f(t+h)-2f(t)).
$$

Thus the off-diagonal value divided by $k$ has upper limit at most

$$
        (r/2)\tau-\epsilon s+(r/4)(f(t-h)+f(t+h)-2f(t)).             \tag{9}
$$

If the right side is strictly smaller than $(r/2)\tau$, the sum argument (5) proves (8). If the remainder vanishes on a subsequence, (8) follows at once. Consequently **failure** of (8) forces the derivative jump $f'_+(t)-f'_-(t)$ to be at least $8\epsilon/r$, by taking $h$ down to zero.

The conclusion holds with the same constants when the vertical line is shifted horizontally through any rational $u$ near zero. Its new images are $B_u=z(u,-1)$, $B'_u=z(u,1)$ and its crossing point is $z(u,0)$ on $[A,A']$. If (8) fails strictly at zero it fails for all these sufficiently small shifts. This follows from continuity in Lemma 6, the transport bound for $H$ and continuity of the wire lengths.

### 7.3. Distinct crossing points

Suppose the fiber of $o$ contains no other point on either coordinate axis. All four endpoints are then different from $o$. If (8) failed, take rational $u_j\to0$ with $z(u_j,0)=\gamma(t_j)$ pairwise distinct and interior. Such a sequence exists by continuity at zero and noncoincidence with $o$. The corresponding $B_j=B_{u_j}, B'_j=B'_{u_j}$ tend to $B,B'$. They stay a positive distance $c$ from $\gamma(t_j)$ for all large $j$.

For a point $V$ write $g_V(v)=d(\gamma(v),V)^2$. Each $g_V$ is convex. At a point of positive distance its derivative jump is twice that distance times the jump for the unsquared distance. Thus §7.2 implies a jump at least $16c\epsilon/r$ for $g_{B_j}+g_{B'_j}$ at $t_j$. In a CAT(0) space $g_V-g_W$ is $2d(V,W)$-Lipschitz along an arclength geodesic by the quadrilateral Cauchy-Schwarz inequality, proved in note B, equation (6). Therefore the jumps for the **fixed** function $g_B+g_{B'}$ at these same points differ from the preceding jumps by at most

$$
                         4d(B_j,B)+4d(B'_j,B').
$$

This would give infinitely many jumps bounded below by a common positive constant for a convex Lipschitz function on a finite interval. Its monotone derivative has bounded total variation, a contradiction. This proves (8) in this case.



### 7.4. A collapsed segment

Here are the details needed to deal with flat portions of the map. The only input on $z$ is its rational-domain continuity and betweenness. Call two nonconstant segments issuing from $o$ equivalent if they share a positive initial segment. Uniqueness of geodesics makes this transitive. Two opposite initial segments on a geodesic remain opposite if continued as geodesics. Indeed the distance of two points moving at equal speed from $o$ is convex, at most twice the elapsed distance and equal to that upper bound for small positive times. It therefore attains that bound for all common times. The triangle equality at unequal distances follows as well, for example by joint convexity with a common dilation factor to sufficiently short distances.

Write $K=z^{-1}(o)\subset\mathbb Q^2$. It is rationally convex. Suppose $K$ contains a nontrivial segment from zero along the horizontal or vertical axis. We may interchange the axes. We use two observations.

**A collinear fiber containing a segment fills its line.** Suppose $K$ is contained in the horizontal axis. Use a rational interior point of the given segment as the coordinate origin, so $K$ contains $[-a,a]\times\{0\}$ in rational points for some rational $a>0$. All points of positive second coordinate have nonconstant image segments from $o$ in one equivalence class. To see this, rescale each ray to height 1, which keeps its class by betweenness. For rational slopes $s,t$ with $2|s-t|<a$, the images of $(s,1),(t,1)$ both lie on the segment from $o$ to $z(2s,2)$. Use respectively $(0,0)$ and $(2(t-s),0)$ as the other ends of the two midpoint constructions in the domain. Both images differ from $o$, hence have common initial segment. A finite chain of small rational steps connects all slopes. The lower half-plane has the same property, and the two classes are opposite by considering points on the vertical line through the chosen origin. If a rational point on the horizontal axis mapped away from $o$, approach it simultaneously from the two open half-planes. The two image sequences have distances equal to the sums of their distances from $o$, contradicting continuity there. This proves the observation.

If a whole axis maps to $o$, the corresponding diagonal has length zero. Keeping an equal fixed symbol at the two sites of that diagonal leaves a nonsingular two-by-two diagonal matrix on the other sites. Hence $H(U)\ge\tau$, which is enough.

**A fiber with interior gives at most two opposite classes.** Otherwise $K$ contains three noncollinear rational points, hence all rational points of a small ball about some rational point $p$. On the complement of $K$, nearby rational points have equivalent image segments. In fact for $x,y$ sufficiently close with both outside $K$, the point $p+2(y-x)$ is in $K$ and both $z(x),z(y)$ lie on $[o,z(2x-p)]$. The closeness threshold can be taken independent of $x,y$.

Every rational $x$ outside $K$ lies outside the real closure of $K$ by continuity. This closure is convex. Strict separation gives an open half-plane containing $x$ and disjoint from that closure. All rational points of such a half-plane have equivalent image segments, by subdivision of straight segments into short rational steps. Two such half-planes with nonopposite inward normals intersect in a nonempty open set containing a rational point. Thus representatives of different classes must have opposite normals. There are at most two classes. If there are two, choose a rational direction having positive dot product with one normal. Points sufficiently far from $p$ in this direction and its opposite belong respectively to the two half-planes. Their images are opposite through $o$ by betweenness. This proves the second observation.

It remains to translate this geometric fact into a value. If a diagonal has length zero we already finished. Otherwise, on each diagonal the two ends either belong to opposite classes or one end is $o$. Orient the two diagonals so their positive ends are in one chosen class or at $o$ and their negative ends are in the other class or at $o$. This orientation is possible also when just one class occurs. Move every endpoint a common fraction $v>0$ of the way from $o$ toward that endpoint, taking $v$ sufficiently small that the four moved points lie on one geodesic in this order by sign. Joint convexity [A, §3] bounds the moved value by $vH(U)$.

Bring the two positive ends to the farther positive point $P$ of the moved configuration. If the original distances from $o$ on the positive side are $a_1,a_2$ and those on the negative side $b_1,b_2$, the transport costs at most $2d(o,P)-v(a_1+a_2)$, since each letter is binary. At $P$ the inverse of the relevant adjacent flattening is a local map. It gives two independent wires to the negative ends, worth $2d(o,P)+v(b_1+b_2)$. Subtracting the cost gives $vH(U)\ge v\tau$. This is stronger than (8). Both flattenings were required because either orientation might be needed.

This completes all cases. By Lemma 6 the expectation of $\tau$ is $4$. Averaging (8) gives $F(U)\ge2r$. Let $r$ increase to the collision entropy per bit, namely $-\log C(p,q)/10$. This proves Theorem 5. $\square$

**Dependencies.** The preflat extension uses Strassen duality, the ordinary spectral-space extension and CAT(0) theorem, joint convexity, the three-point bound and the transport and copying inequalities in [A, §§3–4]. These are independent of modular comparison. The direct proof in §§1–5 remains available for flats without Lemma 6 or the collapsed-fiber analysis. The general coefficient assertion of Theorem 1 for flats does not require invertibility.



## 8. Counting the projected pairs improves the bound beyond 2.9

**Theorem 7.** For every flat and every tensor $U$ allowed in Theorem 1, in particular $W'_2$, one has

$$
                       F(U)>2.90225569288.                           \tag{10}
$$

This section uses the sum law. Its preflat counterpart in §9 requires the invertibility hypotheses. Theorem 5 and the discussion of spectral spaces are not used in the proof of Theorem 7.

The input for Proposition 3 was a collision count of strictly smaller exponential order than the diagonal. Here the count can be larger. Each collision is an ordered quadruple. Many quadruples have the same projection to a given pair of adjacent sites. The gain comes from assigning a separate price to those projections.

### 8.1. A rhombus with two kinds of labels

Use the four sites of §1. In a nonzero tensor $V$, let $L$ be the number of nonzero entries and let $M_-,M_+$ be the numbers of distinct ordered pairs $(x,y)$ and $(x',y')$ in its support. Take local sizes $m,m,n,n$ and $D=\log(mn)$. For $0<t\le1$ set

$$
 R=\sqrt{2+2t^2},\qquad A=2\sqrt2\,t,\qquad B=2R-A,\qquad
 \ell(s)=\sqrt{1-2s+2s^2}.
$$

**Lemma 8.** For every sufficiently small $s>0$ one has

$$
 \begin{split}
 F(V)\ \le\ &sA\log L+\tfrac12 sB(\log M_-+\log M_+)\\
             &+D\big(\ell(s)+\ell(ts)-sR\big).                     \tag{11}
 \end{split}
$$

It holds for preflats as well. It also holds with the two projections $(x,y'),(x',y)$ instead. No constraint on the coefficients is required.

*Proof.* Take

$$
      P=(-ts,ts),\quad Q=(ts,-ts),\quad
      C=(-s,-s),\quad E=(s,s).
$$

Share a label for the full entry between $P,Q$ at cost $sA\log L$. Insert the coefficient at $P$. The pair $(x,y)$ is a function of this label. Copy that pair to $C$, leaving both full labels in place. The price in the copying lemma is the half-perimeter increment from the segment $PQ$ to the triangle $PQC$, times $\log M_-$. The increment is

$$
                    sR-\tfrac12 sA=\tfrac12 sB .
$$

Independently copy $(x',y')$ from the same two points to $E$ at the corresponding price. This second copy is valid with the register at $C$ left untouched.

Now $P,C$ both know $x$, $C,Q$ both know $y$, $Q,E$ both know $x'$ and $E,P$ both know $y'$. Use just the indicated two readers each time to copy one letter to its prescribed outer vertex. The two readers are $sR$ apart. Their distances to the new vertex are $\ell(s)$ and $\ell(ts)$, in one order or the other. The price per bit is thus

$$
                  \tfrac12\big(\ell(s)+\ell(ts)-sR\big).
$$

The four log alphabet sizes sum to $2D$. Erase all inner registers using all-ones maps. This is (11). Reflecting the construction interchanges $b,b'$ and gives the other choice of projections. The proof uses the copying lemma of note C and the mean-width law, with no summation over separate tensors. $\square$

At $s=0$ the right side is $2D$. The derivative is negative exactly when

$$
       A\log L+\tfrac B2(\log M_-+\log M_+)<(1+t+R)D .             \tag{12}
$$

For sequences of tensors with a uniform linear margin in (12) and $D=O(k)$, one fixed $s>0$ gives a uniform linear gap in (11), since $\ell(v)\le1-v+v^2$ for $0\le v\le1/2$.

### 8.2. Distinct pairs in a collision type

Choose $0<r<2$. Independently retain each word in each of two binary codebooks at length $k$ with probability $p=2^{(r/2-1)k}$. Use the first book at both horizontal sites, the second at both vertical sites. The two books are independent even when a word is the same. Both log sizes equal $rk/2+o(k)$ with probability tending to one, by the variance bound.

For an off-diagonal entry divide the positions into the following three classes, each with two possible patterns, and write $d,f,g$ for their fractions.

1. The two horizontal letters disagree, so the two vertical letters also disagree, with $x=y$ and $x'=y'$ at that position. This class has fraction $d>0$.
2. All four letters agree, with fraction $f$.
3. The two horizontal letters agree and the two vertical letters agree but the horizontal and vertical letters differ, with fraction $g$.

Here and below relations between letters in this list refer to one position. One has $d+f+g=1$. There are at most $(k+1)^2$ types. Before selection the number of potential entries at a type is

$$
   2^k \binom{k}{kd,kf,kg} \le 2^{k(1+H(d,f,g))}.
$$

Every one survives with probability $p^4$ since its two horizontal words and its two vertical words are respectively distinct. Write $h$ for binary entropy. The expected surviving count is at most

$$
   2^{k(2r-3+H(d,f,g))}\le 2^{k(2r-2+h(d)-d)},                    \tag{13}
$$

where $H(d,f,g)\le h(d)+1-d$.

For the first pair of projections in Lemma 8 the distances between the two words are both $kg$. For the second pair they are both $k(1-f)$. The number of available ordered pairs at distance $ki$ before selection is $2^k\binom{k}{ki}$. Each survives the codebook test with probability $p^2$, regardless of whether it participates in a surviving collision. Its expected count after the test is bounded by $2^{k(r-1+h(i))}$. For each type choose the better of the two orientations. Concavity and symmetry give

$$
         \min\{h(g),h(1-f)\}\le h\big((1-d)/2\big).               \tag{14}
$$

Use Markov's inequality with factor $(k+1)^5$ on the count in (13) and on the candidate pair counts for the distances. A union bound over the polynomially many tests gives a single choice of both lists, for each sufficiently large $k$, for which $D=rk+o(k)$ and every nonempty off-diagonal type obeys

$$
 \begin{split}
    k^{-1}\log L&\le 2r-2+h(d)-d+o(1),\\
    k^{-1}\log M_\pm&\le r-1+h((1-d)/2)+o(1).
 \end{split}                                                       \tag{15}
$$

All error terms are uniform in the type. An upper bound below one on an unlogged count just means that type is absent. An omitted tensor entry can only reduce the counts. The projections counted here are sets of pairs, with duplicates removed.


### 8.3. The rate and a two-endpoint certificate

Fix $t$ and assume $A+R-1-t>0$. Define

$$
 G_t(d)=
  \frac{A(2+d-h(d))+B(1-h((1-d)/2))}{A+R-1-t}.                     \tag{16}
$$

For every

$$
                0<r<\min\{2,\min_{0\le d\le1}G_t(d)\}
$$

substitution of (15) in (12) gives a positive uniform margin times $k$ for all large $k$. Indeed the normalized difference between the right side and the left side of (12) is at least

$$
              (A+R-1-t)(G_t(d)-r)-o(1),
$$

using $A+B=2R$. By (11), each nonempty off-diagonal type $V_j$ then satisfies $F(V_j)\le 2D-\eta k$ for a fixed $\eta>0$. The inner placements may depend on the type. The tensors $V_j$ on which the sum law is applied all have the same four outer sites.

Let $P_0$ be the restriction to the two books and $T$ its double diagonal. By note C, $F(T)=2D$. Use the sum law on

$$
                         T=P_0+\sum_j(-V_j).
$$

There are at most $1+(k+1)^2$ terms. All type supports are disjoint from one another and from $T$. The overhead is $O(\log(k+1))$ by a shared label, or by a balanced binary tree of additions. In the latter proof, each intermediate partial sum is nonzero because it retains the diagonal if it includes $P_0$ and otherwise has disjoint nonempty supports. Thus the maximum must be achieved by $F(P_0)$ at large $k$. Consequently $kF(U)\ge 2D-O(\log(k+1))$ and $F(U)\ge 2r$. No preflat extension of this summation step is being assumed.

Take the exact decimals $t=0.81475842$ and $d_0=0.295142051435$. For any $0<u<1$ write

$$
                  C_u(x)=-x\log u-(1-x)\log(1-u).
$$

The entropy tangent inequality is $h(x)\le C_u(x)$ throughout $[0,1]$. Replace the first entropy in (16) by $C_{d_0}(d)$ and the second by $C_{(1-d_0)/2}((1-d)/2)$. This gives an affine lower bound $J_t(d)$ on $G_t(d)$, since $A,B$ and the denominator are positive. Rational intervals yield

$$
 \begin{aligned}
  2.902255692885850621&<2J_t(0)<2.902255692885850622,\\
  2.902255692898518253&<2J_t(1)<2.902255692898518254 .
 \end{aligned}
$$

As an affine function is bounded below by the lesser of its endpoint values, this proves (10). The choice of parameters need not be optimal.

The function rhombus in collision.py uses the interval routines of bounds.py, with square roots bounded by integer squares and logarithms by a positive series with explicit tail. It checks the endpoint test above, then independently enumerates the six local symbols up to length six. The count in each type and all four ordered-pair projection counts before selection agree with the formulas. These finite calculations check constants and combinatorics. The asymptotic argument is the one in §§8.1--8.3.



## 9. The improved bound for preflats

**Theorem 9.** With the hypotheses of Theorem 5, every preflat satisfies

$$
                 F(U)\ge 2.902255692882>2.90225569288.              \tag{17}
$$

In particular this applies to $W'_2$. This section is independent of the two- and ten-bit optimizations. It uses the representation from §7 and the two possible pair projections in §8. A single orientation chosen in the Euclidean plane would not suffice for the argument below. The two diagonals can meet at a different angle in each component.

Fix the rational numbers

$$
      r=1.451127846441,\qquad t=0.81475842,\qquad d_0=0.295142051435.
$$

We will show $H(U)\ge (r/2)\tau$ in the notation of §7.2. In this section $H$ denotes a component functional, $h$ denotes binary entropy, and $H_3$ denotes ternary entropy. For a probability triple $(d,f,g)$ as in §8.2 define

$$
   S=2r-3+H_3(d,f,g),\qquad z=S-r,\qquad
   p_i=r-1+h(i)\quad (i=f,g).
$$

We keep the ternary entropy itself in the first bound of (13).

### 9.1. Consequences of a putative violation

Suppose $H(U)<(r/2)\tau$. The collapsed-axis cases in §7.4 already give a contradiction. In the remaining case use the shifted crossings of §7.3 with endpoints $A,A',B_j,B'_j$ and centers $o_j$. The violation persists for all large $j$ by continuity. All four endpoint distances from $o_j$ are bounded below by a common positive constant.

For two nonconstant unit-speed segments $X_s,Y_v$ from $o_j$ write

$$
    k(X,Y)=\lim_{s,v\downarrow0}
                  \frac{s^2+v^2-\operatorname{dist}(X_s,Y_v)^2}{2sv}.
$$

Here $X,Y$ also denote the endpoints. The limit exists in $[-1,1]$ since the comparison inequality of [A, §3] shows the quotient can only increase when either parameter decreases. If $X$ is at distance $a$ then

$$
        \operatorname{dist}(X,Y_v)=a-k(X,Y)v+o(v).                  \tag{18}
$$

Indeed the lower estimate follows by using the limit to bound the comparison cosine at $(a,v)$. For the upper estimate go first to $X_s$ for fixed $s>0$, then to $Y_v$. Divide the excess over $a$ by $v$, let $v\downarrow0$, then $s\downarrow0$. This gives the opposite inequality.

The sum $k(A,B_j)+k(A',B_j)$ is nonpositive. Its negative is the derivative jump of distance to $B_j$ along the horizontal segment at $o_j$, by (18). These jumps tend to zero. To see this directly, use the squared distances as in §7.3. Their jumps differ from those to the fixed $B$ by at most $4\operatorname{dist}(B_j,B)$ and the latter jumps tend to zero along distinct points. The distances are bounded below, so the same holds before squaring. The identical argument works for $B'_j$. Passing to a subsequence, all four cosines converge. Their two column sums vanish. Both row sums are nonpositive by convexity along the vertical segment at each crossing. Thus their limits vanish too, and the limiting array is

$$
    \begin{pmatrix} k(A,B_j)&k(A,B'_j)\\
                    k(A',B_j)&k(A',B'_j)\end{pmatrix}
        \ \longrightarrow\
          \begin{pmatrix} a&-a\\-a&a\end{pmatrix},\qquad |a|\le1 .
$$

Set $c=\sqrt{(1+a)/2}$ and $b=\sqrt{(1-a)/2}$. These are nonnegative with $c^2+b^2=1$.

Use codebooks from §8.2 at this fixed $r$. For each fixed $j$, there must be a limiting off-diagonal type $(d_j,f_j,g_j)$ of normalized value at least $(r/2)\tau_j$ along a subsequence of lengths, with $\tau_j$ the sum of the two diagonal lengths. Indeed, the double diagonal has that limiting value per letter, the whole restriction costs at most $H(U)$ at the shifted placement per letter, and the sum law in the component costs $o(k)$ for the polynomially many types. Take a maximizing type and a convergent subsequence of its three fractions. Then take a further subsequence of $j$ giving a limit $(d,f,g)$. No interchange of the length and crossing limits is needed.

One must have $z\ge0$. If $S<r$, then all the selected types for large $j$ have limiting log counts at most $r-\epsilon$ per letter for some fixed $\epsilon>0$. The short-segment estimate (9) applies to any one tensor with that count, by the same copying argument. The required lower value forces a horizontal jump of at least $8\epsilon/r$ in the sum of distances to the two vertical endpoints. We just proved that both jumps tend to zero.

In particular

$$
      H_3(d,f,g)\ge 3-r,\qquad 1/5<d,f,g<1/2.                      \tag{19}
$$

For any one coordinate $i$, $H_3\le h(i)+1-i$, which is increasing up to $1/3$ and decreasing afterwards, with both boundary values at $1/5$ and $1/2$ strictly below $3-r$. Consequently $S>p_i>r/2$ for $i=f,g$, including strictness when $S=r$.

### 9.2. Midpoints replace the rhombus

At each shifted crossing take a small positive length $v$. The subscripts below denote distance from the crossing, and $[X,Y]$ in this paragraph denotes the midpoint. Use

$$
 \begin{array}{ll}
 C=[A_v,(B_j)_v],& E=[A'_v,(B'_j)_v],\\
 P=[A_{tv},(B'_j)_{tv}],& Q=[A'_{tv},(B_j)_{tv}].
 \end{array}
$$

This orientation uses the projections at distance $kg$ in §8.2. Thus its projection exponent bound is $p_g$. In the opposite orientation interchange $B_j,B'_j$ and use $p_f$.

For any fixed $j,v$, repeat the copying procedure of Lemma 8 in the spectral extension. The increment to add $Z$ to two readers $X,Y$ costs at most

$$
  \tfrac12\big(\operatorname{dist}(X,Z)+\operatorname{dist}(Y,Z)
                                  -\operatorname{dist}(X,Y)\big)
$$

per bit, by the three-point bound in [A, §4]. It remains true when points coincide. Apply the count bounds first, since these increments are nonnegative. Write $S_j,p_{g_j}$ for the exponents at the limiting type at this crossing. After the length limit, the resulting upper bound is

$$
 \begin{split}
 &(S_j-p_{g_j})\operatorname{dist}(P,Q)
  +\left(\tfrac12p_{g_j}-\tfrac14r\right)
        \sum_{\rm sides}\operatorname{dist}(I,J)\\
 &\hspace{3em}+\tfrac14r\sum_{\rm sides}
       \big(\operatorname{dist}(I,Y)+\operatorname{dist}(J,Y)\big). \tag{20}
 \end{split}
$$

The four triples $(I,J,Y)$ are $(P,C,A),(C,Q,B_j),(Q,E,A'),(E,P,B'_j)$. The expression is at least $(r/2)\tau_j$ by the choice of type. For all sufficiently large $j$ every coefficient in (20) is positive by (19).

Here are the estimates after subtracting the value at $v=0$, dividing by $v$, taking the upper limit as $v\downarrow0$, and then the upper limit in $j$. For $PQ$ the bound is $2tb$. For each side it is

$$
                      R_1=\sqrt{c^2+t^2b^2}.
$$

For each sum of two outer distances it is $-(c^2+tb^2)$.

To verify the first two bounds use the squared midpoint inequality twice. For midpoints of pairs $(X_1,X_2),(Y_1,Y_2)$ the squared distance is at most

$$
 \tfrac14\sum_{i,h=1}^2 \operatorname{dist}(X_i,Y_h)^2
    -\tfrac14\operatorname{dist}(X_1,X_2)^2
    -\tfrac14\operatorname{dist}(Y_1,Y_2)^2 .
$$

All the distances on the right, after dividing by $v$, have the stated successive limits from the cosine array and the exact opposite rays. They are the distances of the corresponding multiples of unit vectors $e,-e,l,-l$ with $e\cdot l=a$. In that Euclidean computation the midpoint inequality is an identity. Its four midpoints are $\pm(e+l)/2$ and $\pm t(e-l)/2$, giving the claimed upper bounds, including when one radius is zero. For the last bound use convexity of distance to each fixed outer endpoint at each midpoint and apply (18). For instance the decrease toward $A$ is at least $(1+a)/2$ at $C$ and $t(1-a)/2$ at $P$ in the successive first-order limits. No existence of a plane in the component is needed.

Substitution in (20) and repetition with the other orientation force both inequalities

$$
 \begin{split}
   r(c^2+tb^2)&\le 2tb(S-p_g)+R_1(2p_g-r),\\
   r(b^2+tc^2)&\le 2tc(S-p_f)+R_2(2p_f-r),\qquad
                       R_2=\sqrt{b^2+t^2c^2}.                     \tag{21}
 \end{split}
$$

The next calculation shows that even their sum is impossible.


### 9.3. An inequality uniform in the angle

Write $u(i)=1-h(i)$, $q=(c-b)/\sqrt2$, $w=(c+b)/\sqrt2=\sqrt{1-q^2}$, $p=\sqrt2\,t$, $T=R_1+R_2$ and $K=T-pw$. By (21) the following quantity is nonpositive:

$$
 \begin{split}
 M={}& r(1+t)-2pwz-rT\\
     &+2(R_1-tb)u(g)+2(R_2-tc)u(f).                               \tag{22}
 \end{split}
$$

Both coefficients of $u$ are nonnegative. We will prove strict positivity using only (19) and the angle constraints.

Let $f_0=(1-d_0)/2$, $g=f_0+x+y$, $f=f_0+x-y$, so $d=d_0-2x$. Define

$$
 \begin{array}{ll}
 z_0=r-2+h(d_0)-d_0,&u_0=1-h(f_0),\\
 m=\log(d_0/f_0),& l=\log((1-f_0)/f_0),\qquad n_2=\ln 2 .
 \end{array}
$$

The bound $h''(v)\le-4/n_2$ gives

$$
 \begin{split}
   z &\le z_0+2mx-(8x^2+\tfrac52 y^2)/n_2,\\
   u(f_0+s)&\ge u_0-ls+2s^2/n_2 .
 \end{split}                                                       \tag{23}
$$

Indeed $H_3=h(d)+(1-d)h(1/2+y/(1-d))$ and $1-d<4/5$ by (19). The losses in the first bound are respectively $8x^2/n_2$ and at least $2y^2/((1-d)n_2)$.

Use the following constants and functions. They are written without division by $q$, so the formulas are regular at a right angle.

$$
 \begin{aligned}
 R_0&=\sqrt{(1+t^2)/2},\quad \beta=2(1-t^2)/(1+t^2),\qquad
 R_{1,2}=R_0\sqrt{1\pm\beta qw},\\
 J&=\frac{2R_0^2\beta^2w^2}
    {(1+\sqrt{1-\beta^2q^2w^2})(2R_0+T)},\qquad
 D=p+\frac{2R_0^2\beta w}{T}.
 \end{aligned}
$$

Then $T=2R_0-q^2J$, $(R_1-tb)-(R_2-tc)=qD$ and $1-w=q^2/(1+w)$. Substituting (23) into (22) gives

$$
 M\ge C_0+L_0 x+q^2(A+Ex)+Xx^2+Yy^2+2q y(Cx-lD),                \tag{24}
$$

where

$$
 \begin{aligned}
 C_0&=r(1+t)-2pz_0-2rR_0+2(2R_0-p)u_0,\\
 L_0&=-4pm-2l(2R_0-p),\\
 A&=2p(z_0+u_0)/(1+w)+(r-2u_0)J,\\
 E&=4pm/(1+w)-2l\big(p/(1+w)-J\big),\\
 X&=(16pw+4K)/n_2,\quad Y=(5pw+4K)/n_2,\quad C=4D/n_2.
 \end{aligned}
$$

Here are the only scalar enclosures required:

$$
 \begin{array}{ll}
 C_0>5\cdot10^{-12},& |L_0|<10^{-9},\\
 Y>11,&X-q^2C^2/Y>20,\\
 A-l^2D^2/Y>1/100,& |E+2lDC/Y|<1/2 .
 \end{array}                                                       \tag{25}
$$

For reproducibility, the function all_angles in collision.py verifies these by rational interval arithmetic. The expressions in (25) are even in $q$. Cover $[0,1/\sqrt2]$ by the 142 closed intervals $[i/200,(i+1)/200]$ for $0\le i<142$. Apply the displayed formulas in order, taking lower and upper square roots of each nonnegative interval at the corresponding endpoints. The interval routine bounds logarithms by reducing to $[1,2]$ and taking 43 terms of the series for $2\operatorname{arctanh}((x-1)/(x+1))$ with a geometric tail. All decisive comparisons are between rational numbers. This is a covering argument, not a check of individual angles.

Complete the square in $y$ in (24). By (25),

$$
 M > 5\cdot 10^{-12}-10^{-9}|x|+20x^2+q^2(1/100-|x|/2)>0 .
$$

For the last step, $x^2-10^{-9}|x|\ge-10^{-18}/4$ and $19x^2-q^2|x|/2\ge -q^4/304$ with $q^2\le1/2$. This contradicts (21).

The contradiction proves $H(U)\ge(r/2)\tau$ also for noncollapsed crossings. Lemma 6 gives $\mathbb E\tau=4$, so averaging proves Theorem 9. The interval check pertains specifically to (25). The representation by spectral spaces, passage to the shifted crossings and the combinatorial limits are mathematical arguments in the manuscript.

For a second check on the algebra see Projections.lean. The theorem projection_obstruction proves the contradiction from (21), given the entropy estimates (23), the stated angle relations and the scalar bounds (25). It includes the expansion (24) and completion of the square. The logarithms and estimates in (25) are checked separately as described above. The geometric implications leading to (21) remain outside Lean.


## References and attribution

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=46), Problem 7.13, Remark 7.14, Figure 7 and Remark C.14. The two-point estimate and the value for modular flats are from this reference.
- [A] OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L738-L790), Corollary 4.1, also [§3](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L609-L726) and the [three-point estimate](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L888-L906). For the preflat copying proof see note C, §2 in this directory.
- [AP] Ganesh Ajjanagadde and Yury Polyanskiy, [Adder MAC and estimates for Renyi entropy](https://gajjanag.github.io/doc/allerton15_renyi.pdf), §I. The single-letter Shannon upper bound and entropy subadditivity suffice for the comment after Theorem 4. We do not invoke that paper's conjecture for other orders of entropy.
- [Y] Lei Yu, [A Continuous Projection Converse and a Weighted Construction for Uniquely Decodable Code Pairs](https://arxiv.org/abs/2609.33625), for context on the distinct zero-error problem. No bounds on such codes are used here.
