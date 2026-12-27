# Simultaneous extraction of a shared label and a private pair

**Orchard · Research note E · 28 December 2026 (UTC+8)**<br>
A proposed extension of the tight-supply case of Eto's Question 4.13. This note uses note A for the modular converse. The extraction itself is an exact, independent argument. All logarithms are binary.

## 1. The rate region

A three-tensor $Y$ is tight in the chosen bases if there are injective integer functions on the three alphabets whose sum is constant on its support $E$. Entries there can be arbitrary nonzero rationals. For positive integers $d_1,\ldots,d_m$ let

$$
 B(d_1,\ldots,d_m)=
    \sum_{j=1}^m\sum_{r=1}^{d_j}
      |j,r\rangle_1|j,r\rangle_2|j\rangle_3
       =\bigoplus_{j=1}^m \mathrm{EPR}_{12}(d_j).                         \tag{1}
$$

The third leg of each summand is one-dimensional. When all $d_j=d$ this is the product of an $m$-valued three-way diagonal and a $d$-valued pair on sites 1 and 2. For $d=1$ it is the target in [G, Thm. 2]. For $d>1$ the third site may occur repeatedly and the required first-site rank is $md$.

For distributions $p$ on $E$, let $H_i(p)$ be marginal entropies. For distributions $q$ on $[m]$, set

$$
 a(p)=\min(H_1(p),H_2(p)),\quad c(p)=H_3(p),\quad
 A(q)=H(q)+\sum_j q_j\log d_j,\quad C(q)=H(q).
$$

No restriction on the joint entropy is needed.

**Theorem 1.** Let $X=B(d_1,\ldots,d_m)$ and $Y\ne0$ be tight. Both $e_{\rm ex}(X,Y)$ and $e_{\rm M}(X,Y)$ equal the smallest $b\ge0$ such that

$$
        \forall q\ \exists p:\qquad
                 A(q)\le a(p)+b,\qquad C(q)\le c(p)+b.             \tag{2}
$$

The exponents are those of note A, with $X$ the target. Equivalently their common value is

$$
 \max\left(0,\ \max_{0\le t\le1}
   \left[\log\sum_j d_j^t - g_Y(t)\right]\right),\qquad
 g_Y(t)=\max_p\{t\,a(p)+(1-t)c(p)\}.                                \tag{3}
$$

At each sufficiently large power $n$, exact rational restrictions use at most $2^{bn+O(\sqrt n+\log(n+1))}$ copies. The implied constant can depend on the tensors. Even for a supply without tight support, (2) remains necessary for a modular exponent $b$ in any chosen bases.

For a uniform block size $d$, it suffices to check $q$ uniform. At zero exponent the test reads

$$
 \exists p:\quad H_1(p),H_2(p)\ge\log(md),\qquad H_3(p)\ge\log m .    \tag{4}
$$

In particular the test for an isolated diagonal does not suffice. The proof permits more than one retained edge at each third-site word and controls the maximum multiplicity. This is the point at which the argument departs from the three-sided matching proof in [G, §6].

**More sites.** Each of the three letters of $Y$ may be repeated at all sites of a fixed nonempty group, with the groups disjoint and covering the sites. Repeat the corresponding letters of $X$ in the same groups. Theorem 1 and (4) still hold. This is a statement about repeated labels, with all local maps still separate. It does not allow arbitrary operations on merged groups.

## 2. Necessity and convex duality

Fix nonnegative $\theta_1,\theta_2,\theta_3$ summing to one and use the singleton upper quantum functional $F^\theta$ from note A. For repeated labels, instead use the three cuts separating one whole group from the others. They are non-crossing and on the replicated tensors give the same values as on three legs. Indeed, after grouping letters, the embedding of each single letter as identical copies has a left inverse, and the central projections on the grouped spaces intertwine both maps. One may use complementary shores on invariant powers [VZ, Lemma 6.7].

For $t=\theta_1+\theta_2$,

$$
 F^\theta(X)=\sum_j d_j^t,\qquad
 \log F^\theta(Y)\le\max_p \sum_{i=1}^3\theta_i H_i(p).               \tag{5}
$$

For the first identity use additivity and $F^\theta(\mathrm{EPR}_{12}(d))=d^t$. The rank bound gives the upper inequality for a pair. For the other direction decompose the identity matrix on $(\mathbb C^d)^{\otimes n}$ into its Schur blocks. The two equal projections for a block leave that identity block nonzero, while leg 3 has trivial type. One block has rank at least $d^n/(n+1)^d$. The multiplicity bound in note A gives Specht dimension at least $d^n/(n+1)^{d+d^2}$, hence asymptotic entropy $\log d$. This proves equality including $d=1$. For the second bound in (5), split $Y^{\otimes n}$ by joint type $p$. Each piece has site ranks at most $2^{nH_i(p)}$. Apply the weighted rank bound and sum over at most $(n+1)^{|E|}$ types, using restriction of a direct sum to a sum. Take $n$-th roots. These arguments use [VZ, Thm. 6.8].

By note A, Theorem B, any modular exponent $b$ forces

$$
             \log\sum_j d_j^t\le b+\max_p\sum_i\theta_i H_i(p).       \tag{6}
$$

Here is a direct separation argument. The downward closure in $\mathbb R^3$ of $\{(H_1,H_2,H_3)(p)\}$ is closed and convex by compactness and coordinatewise concavity. It contains $(A(q)-b,A(q)-b,C(q)-b)$ for each $q$ exactly when (2) holds. A point outside a closed convex set has a strict separating functional. Since the set is downward closed, its separating normal can be taken nonnegative and normalized to total one. The maximum over $q$ in that direction before subtracting $b$ is

$$
  \max_q\{H(q)+t\sum_j q_j\log d_j\}=\log\sum_j d_j^t.
$$

This follows by relative entropy against the distribution proportional to $d_j^t$. Consequently (6) for all weights implies (2). Applying the same separation argument to the downward closure of $(a(p),c(p))$ in $\mathbb R^2$ gives the equivalence of (2) and (3). No tightness was used.

## 3. Keeping multiplicity on the third leg

Fix three marginal type classes, of respective sizes $V_1,V_2,V_3$, compatible with some supported joint type in $Y^{\otimes n}$. Use **all** supported triples in their product, so the initial restriction is by three local projections. Write $L$ for the number of edges, $M=\min(V_1,V_2)$, $N=V_3$. Each vertex on side $i$ has degree $L/V_i$ by simultaneous permutation of positions. By tightness two distinct edges share at most one vertex. The same statements apply in the replicated case by choosing one representative per group.

**Lemma 2 (finite selection).** There are local deletions such that the induced support has $T$ edges, every first or second vertex has degree at most one, and each third vertex has degree at most $U$, with

$$
                 T\ge M\,2^{-O(\sqrt n+1)},\qquad
                 U\le 4(1+M/N).                                    \tag{7}
$$

Here and below a real upper bound on an integer load is sufficient.

*Proof.* Let $\Delta=L/M\ge1$, and choose a fixed integer $K\ge16$ larger than twice every absolute letter label. Choose a prime $K\Delta<P<2K\Delta$. Use a subset $S\subset\mathbb F_P$ without nonconstant three-term progressions and with

$$
                |S|/P\ge 2^{-O(\sqrt{\log P}+1)} .
$$

For clarity the classical sphere construction [B] suffices. For large $P$ let $l=\lfloor\sqrt{\log P}\rfloor$ and $r=\lfloor(P/2)^{1/l}/2\rfloor$. Use $l$ digits in $[0,r-1]$ in base $2r$. All numbers are below $P/2$, so there is no wraparound or carry in an equation $x+y=2z$. One squared Euclidean norm contains at least $r^l/(1+l(r-1)^2)$ digit vectors. The midpoint of distinct vectors on the same sphere is strictly inside it. These numbers give the required set since $r\ge(P/2)^{1/l}/4$. Small primes are covered by changing the constant.

Let $\ell_i(w)$ be the vector of letter labels of word $w$, and $b_0$ their constant letter sum on the support. Choose a uniform $h\in\mathbb F_P^n$ and independent uniform $\alpha,\beta\in\mathbb F_P$. Keep vertices with color in $S$, using colors

$$
 \alpha+h\cdot\ell_1(x),\qquad \beta+h\cdot\ell_2(y),\qquad
 \tfrac12(\alpha+\beta+h\cdot(b_0{\bf 1}-\ell_3(z))).
$$

On an edge the first two colors sum to twice the third, so all three must be equal for a surviving edge. Each edge survives with probability $|S|/P^2$. Conditional on its survival the vector $h$ remains uniform. Any other edge meeting it must match the common color at a changed word to survive. This imposes a nonzero linear equation on $h$, by the choice of $K$, so the conditional probability is at most $1/P$. This is the usual tight-support hash [G, §6].

Given that the edge survived, the probability of a collision on either of the first two sites is at most $2\Delta/P<1/8$ (the weak bound $1/8$ suffices). The conditional expected load at its third site is at most $1+L/(NP)\le 1+M/N$. By Markov's inequality the probability that this load exceeds $4(1+M/N)$ is at most $1/4$. Remove each first or second vertex of surviving degree larger than one and each overloaded third vertex. These are simultaneous local deletions using the loads before deletion. More than half the expected survivors remain on average. For some choice of colors this leaves at least

$$
           \frac{L |S|}{2P^2}\ \ge\ \frac{M}{4K}\frac{|S|}{P}
$$

edges. Since $\log P=O(n+1)$ this gives (7). Every remaining edge is identified by its first vertex alone, so its coefficient can be made one there. The deletions do not need a joint projection on edges. $\square$
## 4. Packing and the copy bound

**Lemma 3.** The retained tensor in Lemma 2 supplies $B(d,\ldots,d)$ with $m$ blocks using

$$
                       J=\left\lceil m(d+U)/T\right\rceil             \tag{8}
$$

direct-sum copies. Indeed list the nonempty third vertices in these copies, with weights equal to their degrees. Gather whole vertices until their total first reaches $d$. It is less than $d+U$. Repeat until there are $m$ groups, which is possible by (8). In each group keep exactly $d$ edges, by deleting surplus first vertices. Map all the third vertices in that group to its common output label. Relabel first and second vertices by the group and the edge number. Both are unambiguous because each has degree one. No two output terms coincide. All maps take each input basis vector to zero or a multiple of a single output vector. For replicated letters apply each rule to every copy of its letter, using a coefficient correction at only one site. $\square$

Now split $X^{\otimes n}$ by the empirical distribution $q$ of its common word. Each piece consists of $m_q=\binom{n}{nq}$ blocks of equal size $d_q=\prod_j d_j^{nq_j}$. They satisfy

$$
                   m_qd_q\le2^{nA(q)},\qquad m_q\le2^{nC(q)} .
$$

Use (2) and round a corresponding $p$ to a supported joint $n$-type by rounding counts and distributing the deficit. The error in each marginal entropy is $O(\log(n+1)/n)$ uniformly. This follows from the modulus of continuity of $-x\log x$ on a fixed alphabet. By the elementary multinomial bounds,

$$
            M\ge2^{na(p)-O(\log(n+1))},\qquad
            N\ge2^{nc(p)-O(\log(n+1))}.
$$

Thus (7) and (8) require at most

$$
 \begin{split}
    1+2^{O(\sqrt n+1)}\left(\frac{m_qd_q}{M}
                   +\frac{4m_q}{M}+\frac{4m_q}{N}\right)
                  &\le 2^{nb+O(\sqrt n+\log(n+1))}
 \end{split}
$$

copies. Sum the budgets over at most $(n+1)^m$ target types. This proves exact sufficiency in Theorem 1. Exact exponents dominate modular exponents by note A, §5. Combining with (6) proves the theorem. In fact the construction uses rational coefficients of bit length $O(n+1)$, since the only nontrivial factors needed are reciprocals of products of input coefficients. The maps need not be computationally efficient.

## 5. A conditional spectral minimum

For a three-site ordinary spectral point $\phi$, write $t=\log\phi(\mathrm{EPR}_{12}(2))$. Then $0\le t\le1$ and $\phi(\mathrm{EPR}_{12}(d))=d^t$. The latter follows from monotonicity in the size, multiplicativity and sandwiching $d^l$ between consecutive powers of two. For repeated labels in Theorem 1, take the pair to be the diagonal shared on the union of groups 1 and 2 with pure states elsewhere. The same size argument applies.

**Theorem 4.** For tight $Y$ the minimum of $\log\phi(Y)$ subject to this specified $t$ equals $g_Y(t)$. A modular singleton quantum functional realizes the minimum, using grouped cuts for repeated labels.

*Proof.* Fix $p$ and use the rounded type classes in §4. The selected tensor is a direct sum of pairs of sizes $u_z$, indexed by its nonempty third vertices. Thus its spectral value is $\sum_z u_z^t\ge T U^{t-1}$, since $1\le u_z\le U$. By (7) this gives

$$
       \log\phi(Y)\ \ge\
          a(p)-(1-t)\max(0,a(p)-c(p)).
$$

For $a(p)\ge c(p)$ this is the desired expression. For $a(p)<c(p)$, first tensor with a pair of size $l=\lceil N/M\rceil$ on 1 and 2 at power $n$. Restrict as before, leaving the new pair index unrestricted. The three vertex counts become $lV_1,lV_2,N$ and the edge count becomes $lL$. The ratio $\Delta=L/M$ is unchanged. The proof of Lemma 2 applies with one additional independent hash coordinate, assigning the integers $i,-i,0$ to the extra symbols, $0\le i<l$. There is no modular aliasing since $N\le L$ and hence $l\le\Delta$. Two vertices still determine the third. Now $N\le lM\le N+M$, so the retained third load is bounded by a constant when $M<N$. Consequently

$$
       n\log\phi(Y)+t\log l\ge \log N-O(\sqrt n+1).
$$

Since $\log l/n\to c(p)-a(p)$, subtracting the actual cost of the added pair gives the desired bound. Maximization over $p$ proves the lower inequality.

For attainment minimize the right side of (5) over $\theta=(s,t-s,1-t)$, $0\le s\le t$. The minimum is $g_Y(t)$ by the elementary convex minimax theorem, since the objective is continuous, linear in $s$ and concave in $p$ on compact convex domains. Equivalently, separate the downward closed set of pairs

$$
 \big(tH_1(p)+(1-t)H_3(p),\ tH_2(p)+(1-t)H_3(p)\big)
$$

from $(g_Y(t)+\epsilon,g_Y(t)+\epsilon)$ for $\epsilon>0$. Normalized nonnegative normals have a convergent subsequence as $\epsilon$ decreases to zero. Its limit supplies the required weights. The functional has pair value $2^t$ by §2 and is modular by note A. $\square$

## 6. A two-generator semiring with its entire joint spectrum

On three sites set $W=|100\rangle+|010\rangle+|001\rangle$ and $R=\mathrm{EPR}_{12}(2)$. Write $h$ for binary entropy with the endpoint convention $0\log0=0$. Set

$$
       g(t)=\max_{0\le u\le1/2}\{t h(u)+(1-t)h(2u)\},\qquad
       \mathcal K=\{(x,2^t):0\le t\le1,\ 2^{g(t)}\le x\le2\}.
$$

**Theorem 5.** Both the ordinary and the modular joint ranges of $(\phi(W),\phi(R))$ are exactly $\mathcal K$. For any nonzero $p,q\in\mathbb Z_{\ge0}[x,y]$ the two comparison orders from $q(W,R)$ to $p(W,R)$ agree. They hold if and only if $p(x,y)\le q(x,y)$ throughout $\mathcal K$. Both copy exponents equal

$$
      \max\left(0,\log\max_{(x,y)\in\mathcal K}\frac{p(x,y)}{q(x,y)}\right).
$$

*Proof.* The support of $W$ is tight. By concavity and exchange of sites 1 and 2, the maximizing distribution in Theorem 4 may be taken as $(u,u,1-2u)$, giving $g(t)$. The upper bound $2$ is the asymptotic rank bound in note A. It is attained at weights $(t,0,1-t)$. Indeed the pair on sites 1 and 3 is a restriction of $W$ and has value $2$ there. Move continuously in the segment of weights $\theta_1+\theta_2=t$ from a minimizing point to this upper point. Continuity follows also from the supremum of linear functions with coefficients bounded by the fixed logarithmic leg dimensions. The value on $R$ is constant and all these points are modular by note A. Every intermediate value occurs. Finally apply Strassen duality, with the rational copy-exponent approximation in note A, §5, now in two variables. $\square$

In particular the two coordinates cannot be chosen independently. The lower boundary has $g(0)=g(1)=1$, while $g(2/3)=h(1/3)<1$ by concavity. Merely taking the Cartesian product of the one-variable ranges would include false obstructions.

## 7. Concrete comparisons

Use $Y=W^{\otimes20}$, and write $D(m)$ for a three-way diagonal. Compare the two targets

$$
             X_+=D(2^{14})\otimes R^{\otimes5},\qquad
             X_-=D(2^{17})\otimes R^{\otimes2}.
$$

Both have ranks $2^{19}$ at the first two sites and rank below $2^{20}$ at the third. Their asymptotic ranks equal $2^{19}$ and their asymptotic subranks are the displayed diagonal sizes, by the cut bounds and the direct decompositions. Both pass the resulting tests against $Y$ as well as the uniform singleton quantum test. The latter has log value $20h(1/3)>55/3$ on $Y$, and $14+10/3$ or $17+4/3$ on the targets.

**Positive.** $X_+\lesssim Y$ and $X_+\preceq_{\rm M}Y$. Use $(2/5,2/5,1/5)$ on each factor. Then $h(2/5)>19/20$ and $h(1/5)>14/20$. The diagonal alone obtainable from $Y$ has asymptotic log size $20h(1/3)<19$, so going through a diagonal alone loses this comparison.

**Negative.** $X_-\not\preceq_{\rm M}Y$. In (4) average the twenty coordinate distributions. Entropy subadditivity and concavity give a one-copy distribution meeting the per-copy thresholds if any distribution on the twenty-copy support meets (4). Average again under exchange of the first two sites, giving $(u,u,1-2u)$. It would have to satisfy $h(u)\ge19/20$ and $h(2u)\ge17/20$. For $u\le73/200$, $h(u)\le h(73/200)<19/20$. For $u>73/200$, $h(2u)<h(54/200)<17/20$. The contradiction is strict. Each numerical entropy comparison here is equivalent to an integer comparison by

$$
          2^{n h(j/n)}=n^n/(j^j(n-j)^{n-j}).
$$

The supporting script also tests the separating weight $t=3/4$ by a rational tangent bound. The example concerns asymptotic conversion of powers. It does not claim a single-copy restriction of $Y$ to $X_+$.


**Exact price of the negative comparison.** The same averaging argument works at any slack $b$. Conversely independent copies realize the one-factor entropies multiplied by twenty. Thus the two exponents equal

$$
              \min_{0\le u\le1/2}
              \max\{0,19-20h(u),17-20h(2u)\}.
$$

There is a unique $u_0\in[1/3,1/2]$ with $h(u_0)-h(2u_0)=1/10$. At $u_0$ the nonconstant terms agree. For smaller $u$ the first is larger than its value there, and for larger $u$ the second is larger. This proves exact optimality. Rational interval bounds in mixed.py give

$$
 \begin{split}
   0.36355128964303&<u_0<0.36355128964304,\\
   0.08816805737&< e_{\rm M}(X_-,Y)=e_{\rm ex}(X_-,Y) <0.08816805738 .
 \end{split}
$$

**Finite check.** The support of $W^{\otimes12}$ on weights $(5,5,2)$ has $16\,632$ edges. With $P=337$ the reproducible test keeps eleven edges, with third loads $1,2,2,2,4$. Six copies suffice by (8) with the attained maximum load to produce seven blocks of size four. The script evaluates the resulting maps on every original edge in each copy. It also tests a case with an auxiliary pair of size four, and checks $8500$ small load and target combinations. These tests illustrate the finite construction without replacing the counting proof.

## References and scope

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), Question 4.13.
- [G] David Gehring, [Two cases of Eto's Question 4.7](https://hexagonmath.org/pdf/2612.06053), Theorem 2 and §6. This is the direct predecessor for the diagonal target and the tight-support coloring argument.
- [VZ] Péter Vrana and Jeroen Zuiddam, [The asymptotic spectrum of tensors is connected](https://arxiv.org/pdf/2611.34664#page=49), Theorem 6.8.
- [B] F. A. Behrend, [On sets of integers which contain no three terms in arithmetical progression](https://doi.org/10.1073/pnas.32.12.331), 1946.
- [A] Orchard, *Simultaneous Schur-type transfer in arithmetic tensor geometry*, note A in this directory, Theorems B and C and §5.

The additions proposed here use the asymmetric load bound, the packing argument and an auxiliary pair with its cost accounted for. Arbitrary tight targets, several different private pairs in the target and general non-tight supplies are outside Theorem 1. No conclusion about the rate of conversion of $W$ into a triangle of three pairs follows from the one-pair range in Theorem 5.
