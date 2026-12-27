# Simultaneous production of common and private labels

**Orchard · Research note M · 28 December 2026 (UTC+8)**<br>
A further affirmative case of Eto's Question 4.13. The target is a direct sum of stars. Unlike a single star, it may include a label read by everyone. Every common label may have its own private alphabet at every leaf. We give an exact entropy formula and a finite construction over the rationals. All logarithms are binary.

## 1. Statement

There is a center 0 and a nonempty finite set $I$ of leaves. Party 0 and leaf $i$ share a pair of dimension $d$ denoted $P_i(d)$. Write $[m]=\{1,\ldots,m\}$ and $G(m)=\sum_{u\in[m]}|u\rangle^{\otimes(1+|I|)}$ for a common label. Take positive integers $d_{ji}$ and a target

$$
 X=\bigoplus_{j=1}^m\bigotimes_{i\in I}P_i(d_{ji})
   =\sum_{j=1}^m\ \sum_{z\in\prod_i[d_{ji}]}
                   |j,z\rangle_0\bigotimes_{i\in I}|j,z_i\rangle_i.             \tag{1}
$$

Use the grouped product, direct sum, exact and modular copy exponents of note A, §1. Write $U\ge V$ when a product of rational local maps sends $U$ to $V$. For example $G(J)Y^n\ge X^n$ expresses an exact sum of $J$ local images. Exponents only compare the number of copies. We distinguish them from bounds on coefficients.

We treat either of the following nonzero rational supplies $Y$.

- **A table at the center**, in arbitrary order. In some rational bases of the leaves, $Y=\sum_{z\in E} v_z\bigotimes_{i\in I}|z_i\rangle$ where the $v_z$ at the center are linearly independent. Any finite nonempty relation $E$ is allowed. Write $u_S(p)=H_p(z_S)$ for the entropy in a distribution $p$ on $E$.
- **A tight triple** with two leaves. In some rational bases the support $E$ has injective integer labels on each of the three alphabets whose sum is constant on every edge. Entries on the support are arbitrary nonzero rationals. Write $u_{\{i\}}(p)=H_i(p)$ and $u_I(p)=H_0(p)$ for the marginal entropies at the two leaves and at the center respectively. In particular the last constraint uses the **center** entropy, which may be smaller than the joint entropy of the leaves.

**Theorem 1.** In either case the two copy exponents are equal. Their value is the smallest $b\ge0$ for which

$$
 \boxed{\quad
 \forall q\in\Delta([m])\quad \exists p\in\Delta(E)\quad
 H(q)+\sum_{i\in S}a_i(q)\le b+u_S(p)
       \quad(\varnothing\ne S\subseteq I),\quad}                                \tag{2}
$$

where $a_i(q)=\sum_j q_j\log d_{ji}$. For the minimizing $b$ and every $n\ge1$ an exact restriction exists using at most

$$
                            2^{bn+O(\sqrt n)}
$$

copies. Implied constants may depend on the fixed tensors. The construction has no external catalyst left over. At $b=0$ the criterion is for the two orders in the original question.

**Scope.** Note E gave the tight-triple case with only one private pair, by a more direct construction with small coefficients. Note G allowed any supply when $m=1$. Here both private pairs may be present in a tight triple and, with a table at the center, any number of private pairs may coexist with a common label. For example, whenever $m>1$ and $|I|>1$, the product of all leaf ranks of (1) exceeds the center rank. We make no general claim for an arbitrary supply and such a target.

A dual description uses probability distributions $\lambda$ on nonempty subsets of $I$. Put

$$
 s_i(\lambda)=\sum_{S\ni i}\lambda_S,\qquad
 g_Y(\lambda)=\max_{p\in\Delta(E)}\sum_S\lambda_S u_S(p).
$$

The common exponent is

$$
 \boxed{\quad
 \max\left(0,\ \max_{\lambda}
      \left[\log\sum_{j=1}^m\prod_{i\in I}d_{ji}^{s_i(\lambda)}
                      -g_Y(\lambda)\right]\right).\quad}                        \tag{3}
$$

One can restrict the maximum to families in which intersecting sets are nested. The constraint for all leaves is essential. So are intermediate sets in general.

## 2. From two errors to the entropy conditions

For a distribution $\lambda$ on a laminar family use the upper quantum functional $F^\lambda$ of [VZ] indexed by the corresponding cuts, always taking the shore away from 0. By note A, Theorem B, a modular copy exponent $b$ requires

$$
                 \log F^\lambda(X)-\log F^\lambda(Y)\le b .                  \tag{4}
$$

Here the full leaf set corresponds to the singleton center cut. Each pair has log value $s_i(\lambda)\log d$. Indeed for cuts separating the pair the same Specht type occurs on either side of an identity, and cuts keeping the pair together have only the trivial type. At least one type on the identity block has Specht dimension $d^n$ up to a polynomial factor, by Schur--Weyl duality as in note E, §2. Additivity on direct sums and multiplicativity now give the first term inside the brackets of (3).

For $Y$, on a fixed joint type $p$ in power $n$ the rank on cut $S$ is at most $2^{nu_S(p)}$. For a table there are at most that many projected words on $S$. For a tight triple use the corresponding singleton. The weighted rank upper bound on each piece, followed by a sum over polynomially many types and taking roots, gives $\log F^\lambda(Y)\le g_Y(\lambda)$. Only the rank bound is used on the pieces. A type piece need not itself be a local restriction. This proves the required inequality for every laminar family.

For a table, if $S,T$ cross with nonempty intersection, transfer the smaller of their weights from both to $S\cup T,S\cap T$. This preserves the total mass and every $s_i$. For every $p$ the weighted entropy cannot increase, by submodularity. To justify ending with a laminar family without assuming a finite iteration, fix the vector of $s_i$ and minimize $g_Y$ over that compact fiber. Among minimizers maximize $\sum_S\lambda_S |S|^2$. A crossing transfer would strictly increase this last objective, a contradiction. In a triple all families are already laminar. This proves the necessity of (3) with the unrestricted maximum.

The downward closure of the vectors $(u_S(p))_S$ is closed and convex by compactness and concavity. If a fixed demand vector in (2), after subtracting $b$, lies outside, a separating normal can be taken nonnegative and normalized to have sum one. Maximizing the weighted demand over $q$ gives the first term in (3) by the Gibbs variational formula. This proves equivalence with (2), including the order of the two quantifiers. To prove sufficiency we construct a restriction. The rest of the proof of Theorem 1 uses no spectral duality.
For example take three leaves, $m=1$, $d_i=2$, and a table with rows $(a,a,c)$ for a binary $a$ and a four-valued $c$. Uniform rows pass the singleton and full-set tests at zero exponent. The first two leaves together have entropy at most one, although their demand is two. In this example (2) gives exponent one.

## 3. Selecting a table of the right size

For integers $M,D_i\ge1$ let $P=\prod_i D_i$, $T=MP$ and $D_S=\prod_{i\in S} D_i$. The required output in one block is $G(M)\prod_i P_i(D_i)$. All log sizes will be $O(n+1)$. First we establish a finite result allowing a common label $G(P)$ on both sides. In §6 this label will be removed.

Choose a supported joint $n$-type $p$. For a table let $V_S$ be the number of distinct projections of this type to $S$. For a tight triple let $V_{\{i\}}$ be the size of leaf type class $i$ and $V_I$ the size of the center type class. In both cases

$$
      \log V_S=nu_S(p)+O(\log(n+1)).
$$

All words of any projected type occur, by transitivity of position permutations. Set

$$
       J=\left\lceil\max\left\{1,\ \max_{S\ne\varnothing}
                     \frac{M D_S}{V_S}\right\}\right\rceil,\qquad R=T/J.          \tag{5}
$$

In particular $R\le V_I$ and $R/V_S\le D_{I\setminus S}$.

**Lemma 2.** Using $J$ copies of $Y^n$ one can obtain a table with at least $T2^{-O(\sqrt n)}$ rows. Each row is separately identified at the center, and the tuple of leaf words also identifies the row. For any given nonempty set of leaves $S$, any fixed tuple there occurs in at most $C D_{I\setminus S}$ rows, for a constant $C$ independent of $n,p,M,D_i$. Extra direct copies can raise the row count to any fixed constant times $T$ at cost $2^{O(\sqrt n)}$ and leave these load bounds unchanged.

*Proof for a table.* Change the center vectors to coordinate vectors by an injective identification of their span with the coordinate space. Keep the joint type by a center projection. The number of rows is $V_I$ and the load of each present tuple on $S$ is $V_I/V_S$ by the same permutation symmetry. Retain rows independently with probability $R/V_I$. Conditional on keeping a row, its expected load on $S$ is at most $1+R/V_S\le2D_{I\setminus S}$. By Markov's inequality and a union bound, with conditional probability at least $1/2$ none of these loads exceeds $C D_{I\setminus S}$, for instance with $C=2^{|I|+3}$. Delete every row failing a test, using only the center. Some choice leaves at least $R/2$ rows. Direct sums give the conclusion, since disjoint copies use disjoint leaf letters. $\square$

*Proof for a tight triple.* Restrict to the three marginal type classes. Keep every supported edge there, with their number denoted $L$. Write $V_0=V_I$. The loads before selection are $L/V_i$ at the three single sites. Distinct edges cannot meet in two sites by tightness.

Use the progression-free hashing in note E, Lemma 2, with the following change. Set $\Delta=L/V_0$, choose an odd prime $K\Delta<q_0<2K\Delta$ for a sufficiently large constant $K$, and a set $A\subset\mathbb F_{q_0}$ containing no nonconstant three-term progressions with $|A|/q_0\ge2^{-O(\sqrt n)}$. Take $K\ge16$ larger than twice every absolute letter label. Choose independent uniform shifts $\alpha,\beta$ and a uniform vector $h\in\mathbb F_{q_0}^n$. If the label vectors on a supported edge are $v_0,v_1,v_2$ with sum $c_0{\bf 1}$, the three colors, in order, are

$$
 \tfrac12(\alpha+\beta+h\cdot(c_0{\bf 1}-v_0)),\qquad
 \alpha+h\cdot v_1,\qquad \beta+h\cdot v_2 .
$$

Keep colors in $A$. Additionally retain each center word independently with probability $R/V_0$.

An edge survives with probability $|A|q_0^{-2}R/V_0$, and conditional on this event $h$ remains uniform. A different edge meeting this one must match its common color at a changed vertex to survive. This imposes a nontrivial linear equation on $h$. The chance of any surviving collision at the center is at most $\Delta/q_0<1/K$. At leaf $i$ a second edge has a different center, so its survival also requires an independent center retention. The conditional expected load at that leaf is at most

$$
               1+\frac{L}{V_i q_0}\frac R{V_0}
                     \le 1+\frac R{V_i}\le 2D_{I\setminus\{i\}} .
$$

Delete every center word of surviving degree larger than one and every overloaded leaf word, using the loads before deletion. These are local deletions. The expected number of remaining edges is at least half the expected number surviving, thus at least

$$
       \frac{L |A|R}{2q_0^2 V_0}\ge \frac R{4K}\frac{|A|}{q_0}.
$$

The surviving coefficients may be normalized at the center. The two leaf words identify an edge even before deletion. This proves the lemma. The argument needs a collision bound at just the center. Keeping many neighbors at **both** leaves is what permits two private rates. $\square$

## 4. Sharing the short labels and keeping a pair

**Lemma 3 (finite copying).** Suppose a tensor $Z$ has a common label $h$ with $B$ possible values read by every member of a fixed nonempty set of sites $S$. Let $Z^+$ append this label at the remaining sites, leaving all registers intact. Write $D_S(B)$ for the $B$-valued diagonal on $S$. For some integer $J_B$ with $\log J_B=O(\sqrt{\log(B+1)})$,

$$
                    G(J_B B)Z\ \ge\ Z^+ D_S(B).                               \tag{6}
$$

The implicit constant depends only on the number of sites.

*Proof.* We use the copying argument of [ATG, EU] with an explicit finite choice of digit size. For $S$ equal to the full set the assertion is immediate. Otherwise put $r=|S|$, $l=|S^c|$. Write the labels as digit vectors with $a=\lceil\sqrt{\log(B+1)}\rceil$ digits in base $b_0=\lceil B^{1/a}\rceil+1$. At the old readers introduce local independent all-ones vectors indexed by digit strings $v_1,\ldots,v_r$ and at the new readers do the same for $g_1,\ldots,g_l$. Keep only the terms satisfying, digit by digit over the integers,

$$
       \sum_{j=1}^l(g_j-h)=\sum_{i=2}^r(v_i-v_1).                               \tag{7}
$$

This costs a full diagonal of size at most $(C b_0)^a$ with fixed $C$. Indeed each digit equation is a sum of local integer weights of range $O(b_0)$. Shift the local powers to be nonnegative. Interpolate the required coefficient using that many rational evaluations, increasing $C$ by a constant if necessary. A diagonal selects the same evaluation at every site. Its scalar interpolation coefficient goes on one site. The separate digit extractions multiply costs.

On (7) the quantity

$$
   \sum_j\|g_j-h\|^2=
       \sum_j\|g_j\|^2-l\|h\|^2-2\sum_{i=2}^r h\cdot(v_i-v_1)
$$

is again a sum of local integer weights, since every old reader knows $h$. Select zero by one more interpolation. Now every $g_j=h$, and (7) gives $\sum_{i=2}^r v_i=(r-1)v_1$. Finally extract zero for

$$
        \sum_{i=2}^r\|v_i\|^2-(r-1)\|v_1\|^2
                         =\sum_{i=2}^r\|v_i-v_1\|^2 .
$$

Each of the two last extractions costs $O(1+a b_0^2)$. The $v_i$ now agree and are independent of $h$. Restrict this extra label to $B$ values. Since $\log b_0\le a+O(1)$ and $b_0^a\le 3^a B$, the product of all costs is at most $B2^{O(\sqrt{\log(B+1)})}$. Rounding up and padding with unused labels gives (6). The proof works alongside arbitrary other registers. It does not impose a linear bit bound on the interpolation matrices. $\square$
## 5. Restoring the entire auxiliary diagonal

**Lemma 4.** In the setting of (5), for an integer $J'$ with $\log J'\le\log J+O(\sqrt n)$,

$$
  G(J')Y^n G(P)\ \ge\
       \left(G(M)\prod_i P_i(D_i)\right)G(P).                                   \tag{8}
$$

If $M=1$ one can omit $G(P)$ on both sides with the same bound on the cost.

*Proof.* Use Lemma 2 with at least $2T$ rows. At leaf $i$ assign each letter independently and uniformly to a bin in $[K D_i]$ for a fixed integer $K>2^{|I|+2}C$. For a given row, consider other rows agreeing with it on exactly $S$, where $\varnothing\ne S\subsetneq I$. There are at most $C D_{I\setminus S}$ such rows. The probability that a particular one has all the same bins is

$$
             \frac{1}{K^{|I\setminus S|}D_{I\setminus S}}.
$$

Sum over $S$. With probability at least $1/2$ the row has no such rival. There is no distinct row with all the same leaf letters. Hence some assignment leaves at least $T$ good rows, which can be selected exactly at the center.

The center and leaf $i$ each read bin $i$. Apply Lemma 3 to that bin, for each $i$. Now every leaf, given just its own letter and all the bins, identifies the entire row. Indeed another possible row would have agreed at that leaf and had identical bins. Thus the tensor on any $T$ good rows becomes $G(T)$ by separate relabelings. These relabelings leave the independent pairs from (6) alone. Restrict the pair for $i$ to $D_i$. The common diagonal used for all copying has size

$$
             \prod_i (K D_i)J_{K D_i}\le P\,2^{O(\sqrt n)} .
$$

Split $G(T)=G(M)G(P)$ and absorb the extra factor into $J'$. This proves (8). In particular, $G(P)$ has been returned as an independent tensor. Merely having $P$ different strings somewhere among the outputs would not suffice.

For $M=1$ take exactly $T=P$ rows before binning. Test the empty agreement set too. Its contribution to the failure probability is at most $K^{-|I|}$. Thus at least $P/2$ distinct tuples of bins are possible. Map each leaf to its bin, and keep one row per distinct tuple at the center. This gives the star on a subset of density at least $1/(2K^{|I|})$ of the enlarged box. Independent permutations of the bin alphabets cover the original box of size $P$ with $O(1+\log P)$ such translates. This follows by independent sampling and a union bound on uncovered tuples. In each copy the center keeps just the tuples assigned to that copy and changes their labels to the desired output coordinates. Project all leaves onto the original alphabets. The sum is exactly the requested star. $\square$
## 6. Removing the auxiliary input at finite cost

When $m=1$, (2) gives a supported distribution $p$ satisfying all the required inequalities. Round its probabilities to a supported joint $n$-type with total variation $O(1/n)$ by rounding counts and distributing the deficit. The errors in $n u_S$ are $O(\log(n+1))$, uniformly, by the entropy continuity bound on fixed alphabets. Take $D_i=d_{1i}^n$, $M=1$. Equations (2) and (5) give $\log J\le bn+O(\log(n+1))$. Apply the last assertion of Lemma 4.

Now let $m\ge2$. Decompose $X^n$ by the empirical distribution $q$ of the common labels. Each piece is a direct sum of at most $2^{nH(q)}$ equal stars with pair sizes $2^{na_i(q)}$. Local permutations align the factors because the label sequence is known to all sites. It suffices to produce each such piece with a uniform cost bound. There are at most $(n+1)^m$ pieces.

**Uniform reserve.** There exists a fixed $\delta>0$ such that in (2) we may replace $H(q)$ by $c(q)=\max\{H(q),\delta\}$. To see this let $d_{\max}=\max_{j,i}d_{ji}$ and take

$$
         \delta=\tfrac12\log\big(1+(m-1)d_{\max}^{-|I|}\big).
$$

For any probability vector $\lambda$ on nonempty $S$, put $w_j=\prod_i d_{ji}^{s_i(\lambda)}$. Since $1\le w_j\le d_{\max}^{|I|}$,

$$
      \log\sum_j w_j\ \ge\ \max_j\log w_j+2\delta
                   \ \ge\ \sum_j q_j\log w_j+2\delta .
$$

The left side also dominates $H(q)+\sum_j q_j\log w_j$. Thus the same separating-hyperplane argument as in §2 proves the claim. Small types may use **more** common output than their final demand, with no increase in the exponent. The distribution $p$ may depend on $q$.

Fix a type $q$, abbreviate $c=c(q)$, $a_i=a_i(q)$, and choose a supporting $p$ for this enlarged demand. For any length $l\ge1$ use

$$
          M_l=\lceil 2^{cl}\rceil,\qquad
          D_{li}=\lceil2^{a_i l}\rceil,\qquad P_l=\prod_i D_{li}.
$$

Round $p$ to length $l$ as above. By (5) and (8), for constants $C_1,C_2$ uniform in the type and length, we can produce

$$
      G(M_l)\prod_i P_i(D_{li})
$$

using at most $2^{bl+C_1\sqrt l}$ copies at that length if we can borrow $G(P_l)$. We recover $G(P_l)$ intact. Moreover $\log P_l\le C_2 l$ where we may take $C_2=|I|(1+\log d_{\max})$.

**Scheduling the lengths.** Start with a constant diagonal $G(K_0)$, paid for by a constant copy factor, where $\log K_0\ge2C_2$. After processing $s$ positions, the available diagonal has log size at least $\log K_0+\delta s$, independent of the already produced pairs. Take the next block of length

$$
                l=\min\{n-s,\ \lfloor(\log K_0+\delta s)/(2C_2)\rfloor\}.
$$

Care is needed if the available dimension is not divisible by $P_l$. At a step from dimension $K\ge P_l$, one extra binary copy gives $G(2K)\ge G(\lceil K/P_l\rceil)G(P_l)$. Use the second factor, recover it and truncate the two factors together to $G(K)$. This restores the entire old register before adjoining $G(M_l)$. No independence from future uses is lost.

Except for the possible last truncation, lengths are bounded above and below by fixed positive multiples of $1+s$. Thus $1+s$ grows at least geometrically until the last step. There are $O(\log(n+1))$ steps, and $\sum_l\sqrt l=O(\sqrt n)$ by summing the geometric series backwards. The total log copy cost is at most $bn+O(\sqrt n)$, including the binary factors. The final common dimension is at least $2^{cn}$ and every pair dimension is at least $2^{a_i n}$. Truncate to the requested type piece. Summing over types proves the asserted finite bound.

Fixed rational basis changes can be included in the local maps. Rounding exact fixed blocks gives the modular direction for every exponent as in note A, §5 and the Chinese proof of note G. Thus Theorem 1 follows. The hashing, interpolation and scheduling only prove existence of linear maps. This argument with rational interpolation gives no polynomial time or uniform height bound. Note O replaces interpolation to obtain a linear bound on bit length. $\square$

## 7. A conditional minimum on the spectrum

For either supply fix a feasible vector $s$ of pair values, meaning $0\le s_i\le1$ and $\sum_i s_i\ge1$. This is exactly the convex hull of the nonzero binary vectors. Indeed the polytope defined by these inequalities has just those vertices, as two fractional coordinates can be perturbed oppositely, and a single fractional coordinate cannot make the sum exactly one. There is at least one distribution $\lambda$ with these inclusion probabilities.

**Corollary 5.** Among ordinary spectral points $\phi$ with $\log\phi(P_i(2))=s_i$ for all $i$, the minimum of $\log\phi(Y)$ is

$$
                   \min_{\lambda:\,s_i(\lambda)=s_i} g_Y(\lambda).              \tag{9}
$$

It is attained by a modular upper quantum functional on a laminar family. In a tight triple the weights of the two singleton leaves and the joint leaf set are $1-s_2,1-s_1,s_1+s_2-1$ respectively. Ordinary points may give different prices for a pair between the leaves. That third price has not been prescribed.

*Proof.* A spectral point has pair values in $[0,1]$. The product of all center pairs of size two restricts to the common binary label by keeping only equal tuples at the center. This explains the sum condition. Fix a distribution $p$. Consider the linear program with **unrestricted signs** on its variables

$$
  \max_{c,a_i\in\mathbb R}
       \left\{c+\sum_i s_i a_i:
              c+\sum_{i\in S}a_i\le u_S(p)\quad(S\ne\varnothing)\right\}.          \tag{10}
$$

Its dual minimizes $\sum_S\lambda_S u_S(p)$ over precisely the probability distributions in (9). The primal is feasible and this dual set is nonempty.

To realize a lower bound on $\log\phi(Y)$ from any feasible rates, fix nonnegative integers $C,B_i$ with $c+C>0$ and $a_i+B_i\ge0$. Enlarge the **supply** by $G(2^C)\prod_i P_i(2^{B_i})$ and augment $p$ by the independent uniform labels of these tensors. The supply still has the same form. In the tight case all the factors are tight and their injective labels combine by taking successively large integer place values. On each $S$ the entropy bound increases by $C+\sum_{i\in S} B_i$. Thus the enlarged supply can produce common and private rates $c+C,a_i+B_i$ with subexponential overhead. Use Lemma 4 and the schedule in §6 with reserve $c+C$, rounding the fixed distribution and output sizes at each length. Monotonicity and multiplicativity give

$$
    \log\phi(Y)+C+\sum_i s_i B_i
           \ \ge\ c+C+\sum_i s_i(a_i+B_i),
$$

where $\phi(P_i(d))=d^{s_i}$ as in note E. Cancelling proves the lower bound (10). Allowing signed rates in this argument matters. Imposing signs in the linear program would replace the fixed inclusion probabilities in (9) by lower bounds.

Maximize in $p$ and use convex minimax on the two compact convex sets. The weighted sum of entropies is continuous, concave in $p$ and linear in $\lambda$. This gives the right side of (9). An optimal $\lambda$ can be chosen laminar by §2. The corresponding functional has the specified pair values and the upper bound from §2, so it attains the minimum. $\square$
### 7.1. Literal repetitions of the labels

Theorem 1 also applies when each party is replaced by a fixed nonempty group of readers of its basis label, with groups disjoint and covering the new sites. In this statement replicate the actual words in the tight bases or in the normalized table with one center letter per row. Replicate the words in (1) in the same groups. This does not include a general linear encoding into a group.

For necessity use the cuts that separate the unions of the designated leaf groups. On a replicated tensor the grouped basis embeddings intertwine all permutations of the positions and have left inverses. Hence the same types occur for the cuts used in §2. For sufficiency the base projections, color assignments, relabelings and tests using a center letter can all be repeated locally. Multiply the coefficient at just one reader. For (6) take all the center and corresponding leaf readers as the old set and all the other readers as the new set. The resulting independent pair is now a label repeated on its two groups, as required. The direct-sum labels are common to everyone. Thus no joint map on a group is needed.

## 8. An explicit comparison beyond one private pair

Let $W=|100\rangle+|010\rangle+|001\rangle$, let $Y=W^6$, and take

$$
                   X=G(16)P_1(2)P_2(2).
$$

Each singleton rank of $Y$ is $64$. Those of $X$ are $(64,32,32)$. Every cut rank permits the conversion. The product of leaf ranks is much larger than the center rank. A common label with just one private pair would have two equal largest ranks, which is also different from this case.

By Theorem 1 both costs are the minimum over $x\in[0,1]$ of

$$
         \max\big\{0,\ 6-6h(x),\ 5-6h((1-x)/2)\big\},                           \tag{11}
$$

where $h$ is binary entropy. In fact one may average the six position laws. Subadditivity followed by concavity bounds all three entropies by those of six independent letters with that common law. Averaging the two leaf probabilities can only increase the smaller of their entropies, and the resulting law is attainable as a product. The same argument makes the common-label type uniform, which maximizes its demand.

For $1/3\le x\le1/2$ the first nonconstant cost decreases and the second increases. For $x<1/3$ the center cost is at least its value at $1/3$. For $x>1/2$ the leaf cost is at least its value at $1/2$. The unique crossing is therefore optimal. With rational logarithm enclosures, the equation and the value are

$$
 \begin{aligned}
       h(x)-h((1-x)/2)&=1/6,\\
       0.47384092946&<x<0.47384092947,\\
       0.01185219256&< e_{\rm M}(X,Y)=e_{\rm ex}(X,Y)<0.01185219257 .
 \end{aligned}                                                                \tag{12}
$$

Equivalently, for the rate measured in copies of $X$ per copy of $W$ with subexponential overhead, the optimum is

$$
              \max_{1/3\le x\le1/2}
                    \min\{h(x)/6,\ h((1-x)/2)/5\}
               \in (0.16632783454,0.16632783455).                               \tag{13}
$$

For rational rates apply Theorem 1 to the corresponding integer powers on both sides. Approximation gives the supremum. The crossing for (13) satisfies $5h(x)=6h((1-x)/2)$ and is different from the crossing in (12). Reducing the common label from $16$ to $8$ permits the two private binary labels with just five copies of $W$ at zero copy exponent. Use center probability $1/2$ and leaf probabilities $1/4$ each.


### 8.1. A cycle can yield two squares, but not in one copy

Consider the two tables

$$
 \begin{split}
 Y_8&=\sum_{u\in\mathbb Z/4,\ d\in\{0,1\}} |u,d\rangle_0|u\rangle_1|u+d\rangle_2,\\
 X_8&=G(2)P_1(2)P_2(2).
 \end{split}                                                                    \tag{14}
$$

The addition in (14) is modulo four. The leaf graph of $Y_8$ is a cycle of length eight. That of $X_8$ is two disjoint complete two-by-two blocks. Both have ranks $(8,4,4)$. The uniform law on the cycle gives entropies $(3,2,2)$, so (2) holds at zero. The reverse comparison is not asserted.

There is no one-copy exact restriction $Y_8\ge X_8$. Such maps would have to be invertible by the singleton ranks. The center slice space of $X_8$ contains $A\otimes B$ for two-dimensional leaf spaces $A,B$. This property is invariant under the invertible maps. In a coordinate support space, the union of the coordinate supports of $A$ times that of $B$ must then be contained in the edge set. Each union has at least two elements. A cycle of length eight contains no such rectangle. In particular the finite one-copy cost stays at least two for this example at every positive power. Indeed the common neighborhood of a family of $2^n$ row words in the $n$-fold product has size at most one. If it is nonempty then each position admits at most two row letters. To attain $2^n$ every position must use two, which then have just one common neighbor in each position.

For a direct construction use the parity of each leaf letter as its bin. From its own letter and the other parity each leaf recovers both letters. In length $l$ the two bin words each have $2^l$ values. Applying Lemma 3 twice thus yields $G(8^l)$ and both independent pairs of dimension $2^l$, using $G(4^l)$ and $2^{O(\sqrt l)}$ copies. Return $G(4^l)$ from $G(8^l)$ and keep $G(2^l)$ for the output. The schedule in §6 removes the initial auxiliary requirement. This instance uses no probabilistic selection, no analytic entropy estimates and no spectral theorem for the exact restriction. The cycle and squares here refer to the support graphs of three-site tensors. They are separate from the four-site placement of note F.


## 9. Scope and sources

The initial progression-free selection comes from the usual tight-support method. The new steps proposed here are the control of all leaf loads, using one independent bin per leaf with a pair returned at the same time, and the finite removal of the common auxiliary label. Monotonicity for the two-error order on the cuts in §2 uses the additional argument of note A. The copying method itself is due to [ATG, EU]. No general classification of the asymptotic spectrum is used or claimed.

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), Definition 4.1 and Question 4.13.
- [G] David Gehring, [Two cases of Eto's Question 4.7](https://hexagonmath.org/pdf/2612.06053v1), especially the common diagonal target and the hashing construction in §6. The earlier question number is used in the title.
- [VZ] Péter Vrana and Jeroen Zuiddam, [The asymptotic spectrum of tensors is connected](https://arxiv.org/pdf/2611.34664#page=49), Theorem 6.8.
- [ATG] OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L738-L790), Corollary 4.1.
- [EU] OpenAI, [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/ew.tex), Proposition 5.2.
- [B] F. A. Behrend, [On sets of integers which contain no three terms in arithmetical progression](https://pmc.ncbi.nlm.nih.gov/articles/PMC1078964/).
