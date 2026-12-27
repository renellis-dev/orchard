# Exact signed maps for common and private labels

**Orchard · Research note O · 28 December 2026 (UTC+8)**<br>
With unrestricted coefficients the comparison in note M is asymptotic. We prove a stronger finite statement about its arithmetic. An integer sum test can be implemented by a short sum of products of signs. As a consequence the eight-cycle example requires no fractions, no large entries and no error terms at any power.

## 1. Results

Write $G(r)$ for the $r$-valued common diagonal and $P_i(d)$ for the $d$-valued pair between the center and leaf $i$. Powers are grouped by site. A signed matrix has entries in $\{-1,0,1\}$. We call

$$
          X^n=\sum_{j=1}^{J}\left(\bigotimes_i A_{ji}\right)Y^n                   \tag{1}
$$

signed if every local matrix is signed, including at the center. There is no overall scalar in this definition. All logarithms are binary.

**Theorem 1.** Let $D$ be a simple $d$-regular bipartite graph with $md$ vertices on each side, $m,d$ positive integers. Put

$$
       Y_D=\sum_{(x,y)\in D}|x,y\rangle_0 |x\rangle_1 |y\rangle_2,
       \qquad X=G(m)P_1(d)P_2(d).
$$

If $m\ge d$, a signed (1) exists at every power $n\ge1$ with

$$
                            \log J=O(n^{2/3}).                                    \tag{2}
$$

The same identity works over every commutative ring with identity, using the images of the same integers. If $m>d$ one may use $O(\sqrt n)$ in (2).

For $d=m=2$, take the cycle of length eight, with edges $(x,x)$ and $(x,x+1)$ modulo four. Even over the rationals no single product of local matrices suffices at any positive power, by note M, §8.1 and the formal proof in Cycle.lean. Yet signed matrices give copy exponent zero. Note P shows why the negative sign is important.

**Theorem 2.** In either case of note M, Theorem 1, let $b$ be its copy exponent for fixed rational $X,Y$. There are exact restrictions at each power with

$$
 \begin{gathered}
  s_n X^n=\sum_{j=1}^J\left(\bigotimes_i B_{ji}\right)Y^n,\qquad
  \log J\le bn+O(\sqrt n),\\
  1\le s_n\le 2^{O(n)},\quad B_{ji}\text{ integral},\quad
  \|B_{ji}\|_\infty\le 2^{O(n)}.
 \end{gathered}                                                \tag{3}
$$

The scalar $s_n$ is an integer. It may be taken to be one in the displayed table bases with unit entries, or for a tight triple with coefficients in $\{-1,1\}$ on its support and the displayed target. In (3) all maps away from the center may be taken signed, at the expense of a polynomial factor in $J$. We do not deduce (2) from an exponential bound on coefficients.

The additional feature in (3) is attainment at the bound of note M with one fixed linear bit bound. Merely repeating fixed successful blocks for each desired excess exponent can give bit bounds with arbitrarily different slopes. All statements concern maps that exist, without a claim of efficient search.

## 2. Signed integer sum tests

**Lemma 3.** Fix $k\ge2$. For $0\le x_i<N$ integral and any integer $t$ the indicator $[\sum_i x_i=t]$ is an integer sum of at most

$$
                     C_k N (1+\log N)^{C_k}                                      \tag{4}
$$

products $\prod_i f_{ji}(x_i)$ of signed functions. The bound uses the three-primes theorem with almost equal summands [MMS]. An elementary alternative below gives $N2^{O_k((1+\log\log(2N))^2)}$, which also suffices for Theorems 1 and 2.

This is a bound on the number of separated products with the indicated **entries**. Polynomial multiplication over general algebras has a long history, including [CK]. We spell out the sign and division constraints here. A bound on arithmetic operations alone would not establish them.

*Proof.* Put $L=\lceil\sqrt N\rceil$. Each letter has low and high digits $x_i=l_i+L h_i$, both in $[0,L)$. Write $t=t_0+Lt_1$ with $0\le t_0<L$. Test the at most $k$ possible carries $e=0,\ldots,k-1$. At most one of them can pass. The two required equalities are

$$
       A=\sum l_i-(t_0+Le)=0,\qquad B=\sum h_i-(t_1-e)=0 .
$$

Discard a choice if either target sum is outside $[0,k(L-1)]$. Thus $|A|,|B|<kL$.

For an odd prime $m>2kL+1$ or a power of two $m>2kL+1$, put $b_m=\lfloor m/2\rfloor$. We have the identity

$$
   \sum_{j=0}^{m-1}\big([A+jB\equiv 0]-[A+jB\equiv b_m]\big)
                  =m[A=0][B=0],                                                 \tag{5}
$$

where congruences here are modulo $m$. When $B=0$ the range of $A$ proves the identity. Otherwise $g=\gcd(B,m)$ divides $b_m$. Indeed $g=1$ in the prime case, and $g$ is a proper power-of-two divisor in the other case. The two counts are equal, as shifting by $b_m$ permutes the multiset of residues.

Choose a power of two $M$ between $16kL$ and $32kL$. For sufficiently large $L$, [MMS] with exponent $2/3$ gives

$$
                p_1+p_2+p_3=M+1,\qquad |p_i-(M+1)/3|\le(M+1)^{2/3}.
$$

In particular all three are odd primes above $2kL+1$. Add (5) for the three primes and subtract it for $M$. The coefficient of $[A=0][B=0]$ is exactly one. This subtraction is over the integers, including before any reduction of characteristic.

Each residue test in (5) is a sum of at most $k$ exact sum tests on the new letters $(l_i+jh_i)\bmod m$ in $[0,m)$. Indeed reduce the desired residue to $[0,m)$ and allow adding $0,m,\ldots,(k-1)m$. A minus sign can be assigned to the first factor. Local substitution into signed functions preserves their range. Writing $R(N)$ for the maximum minimum length on alphabets of size at most $N$ gives

$$
                      R(N)\le 8 k^2 M R(M).
$$

For $N$ below a fixed threshold use the sum of individual entries. Above it, $M\le C\sqrt N$ and $M<N$. After division by $N$ the factor paid at each stage is at most $8 k^2 C^2$, and there are $O_k(1+\log\log(2N))$ stages. This proves (4). $\square$

### 2.1. An elementary alternative

For completeness one can use *adjacent* moduli after changing the projection. A plain subtraction for arbitrary adjacent moduli need not satisfy (5).

For a modulus $m\ge2$ let $P$ be its distinct prime divisors. On residues form the signed function

$$
 w(s)=\sum_{J\subseteq P}(-1)^{|J|}
                  \left[s\equiv\sum_{p\in J}m/p\pmod m\right].
$$

All the subset sums are distinct. A difference divisible by $m$ gives, after division by $m$ and multiplication by $\prod_{p\in P}p$, a relation that modulo each $p$ forces its two membership bits to be equal. In particular $w(0)=1$. If $0<|B|<m$, the subgroup it generates contains $m/p$ for some $p\in P$. Pair the subsets differing at this $p$ to see that $\sum_{j=0}^{m-1}w(s+jB)=0$ for any $s$.

Let $\tau(m)$ count the positive divisors. We can choose a residue $r$ with $w(rA)=0$ for all $0<|A|<kL$ provided $m>2kL\tau(m)^2$. Indeed for each fixed supported residue and nonzero $A$ at most $\gcd(A,m)$ values are forbidden. Use $|\operatorname{supp} w|\le\tau(m)$ and

$$
        \sum_{i=1}^{kL}\gcd(i,m)
        \le\sum_{d\mid m} d\lfloor kL/d\rfloor\le kL\tau(m).
$$

The chosen $r$ need not be a unit. Now $\sum_{j=0}^{m-1}w(rA+jB)=m[A=0][B=0]$.

Two consecutive usable moduli exist with $m=O_k(L(1+\log L)^2)$ and both divisor counts $O_k(1+\log L)$. In fact $\sum_{i\le 2Q+1}\tau(i)\le(2Q+1)(1+\ln(2Q+1))$ by counting multiples. For large $Q$ fewer than $Q/3$ of these integers have more than $12(1+\ln(2Q+1))$ divisors. So some $m,m+1$ in $[Q,2Q+1]$ both pass. Take $Q$ of size $C_k L(1+\log L)^2$ with a sufficiently large constant. Subtract the two expressions. This uses only the stated many signed residue tests on letters $(r l_i+j h_i)\bmod m$. In the recurrence for $R(N)/N$ the per-stage factor is now at most a fixed power of $1+\log(2N)$ and the number of stages is still $O_k(1+\log\log(2N))$. This proves the second bound without [MMS].
## 3. A signed replacement for interpolation

Use note M, Lemma 3, with readers of an existing label $h$ numbered $1,\ldots,r$ and the remaining sites numbered $1,\ldots,l$ separately. The case of no remaining sites is immediate. For $B$ values of $h$ take the digit length $a$ and base $b_0$ in that lemma. The two types of auxiliary vectors are $v_i$ at old readers and $g_j$ at new readers. We want the indicator that all $g_j=h$ and all $v_i=v_1$. To see exactly which integer tests are needed, put

$$
 \begin{split}
  C&=\sum_j(g_j-h)-\sum_{i=2}^r(v_i-v_1),\\
  E&=\sum_j\|g_j\|^2-l\|h\|^2-2\sum_{i=2}^r h\cdot(v_i-v_1),\\
  F&=\sum_{i=2}^r\|v_i\|^2-(r-1)\|v_1\|^2 .
 \end{split}                                                                     \tag{6}
$$

Each coordinate is a sum of local integers. When $C=0$, $E$ is the sum of squared differences from $h$ at the new readers. If also $E=0$, $F$ is the sum of squared differences from $v_1$ at the remaining old readers. The converse follows by substitution. Hence the desired indicator is $[C=0][E=0][F=0]$.

For each coordinate shift each site's local weight to be nonnegative by adding a fixed integer. Shift its target by the total amount. Use a radix strictly larger than the largest possible sum and the target in each coordinate. Bounds $O_k(b_0)$ work at each of the $a$ digits and $O_k(1+ab_0^2)$ at the last two coordinates. Pack them **together** using these mixed radices. There is no carry, so there is one exact sum test with alphabet size at most

$$
                  (C_k b_0)^a C_k^2(1+ab_0^2)^2
                     \le B\,2^{O_k(\sqrt{\log(2B)})}.
$$

Lemma 3, with either bound, gives at most $B\,2^{O_k(\sqrt{\log(2B)})}$ signed products. For $k=1$ the indicator is local. Pad the product list to a multiple of $B$.

In each summand a site keeps its original registers and appends its own new vector, weighted by its signed function of the local data. Restrict the common $v$ to $B$ values. Summing over the copy index gives the copied label and an **independent** diagonal of size $B$ at the old readers. Thus (6) of note M holds with signed local matrices, no scalar and the same cost bound. Importantly, for fixed local input and fixed summand a specified appended value has a single coefficient in $\{-1,0,1\}$. The construction makes no use of the tensor coefficients.

## 4. Control of the full composition

*Proof of Theorem 2.* Use the selection, assignment of bins and ordering of blocks in note M. In each block of length $l$ the number of sites is fixed, the number of successive stages is bounded in terms of the fixed tensors, and all active dimensions are at most $2^{O(l+1)}$. This includes the working copy registers for that block. Registers accumulated from earlier blocks but unused in the present operation are tensored with identities. In particular, when the common register is split into a part retained and a part used, the split and the final truncation are partial coordinate permutations. It is immaterial if the retained part is much larger than the final short block.

Each selection, application of a signed copy map, relabeling and truncation has entries of magnitude at most one, apart from normalization of the supply and fixed changes of bases. In the table case choose one rational map at the center taking its independent vectors to the coordinate vectors and repeat it in the power. In the tight case the surviving support coefficient is a product of $l$ fixed nonzero entries and may be inverted at the unique center word. Consequently all normalizations in that block have denominators dividing $D^l$ for some fixed positive integer $D$, and magnitude at most $D^l$ after increasing $D$ if necessary. Fixed rational changes of coordinates on the input and output have the same property. Choosing a common multiple across the finitely many sites and types of operations only changes $D$.

After clearing these factors, a row of the local composition in one block has absolute row sum at most $2^{O(l+1)}$. This follows by the product bound on maximum absolute row sums, also for matrices tensored with unused identities. Over the schedule the lengths sum to $n$ and the number of steps is at most $n$. All changes may therefore be cleared by a common factor per site of the form $D_1^n$, with $D_1$ independent of the output type and the copy. This proves (3), using note M for the count. No denominator was used when all input support coefficients in the stated bases were signs and the center was already a coordinate register in the table case.

For each map away from the center expand every integer entry in binary, with its sign. This gives $O(n+1)$ signed matrices with integer coefficients $2^j$, by taking the same digit position throughout a matrix. Expand independently at the fixed number of leaves and move the product of all powers of two to the center. This still costs only $2^{O(n)}$ in magnitude and a polynomial factor in copies. $\square$

A useful consequence of (3) is that the modular maps can be made with zero large divisible error and height slope at most $c+C$ at precision $c$, for a fixed $C$ independent also of the excess copy exponent. Multiply the center maps by $\lfloor 2^{(c+C)n}/s_n\rfloor 2^{-(c+C)n}$. The small error is at most $s_n 2^{-(c+C)n}\|X\|_\infty^n$ and the magnitude and denominator bounds follow by choosing $C$ large enough. In the integer case $s_n=1$ no rounding is required.

## 5. Signed composition on regular graphs

A product of signed matrices may have large entries. We give a separate construction to retain signs throughout (1).

**Lemma 4.** At length $l\ge1$ write $P=d^{2l}$ and $T=m^l P$. For any divisor $q$ of $m^l$ with $q\ge d^l$ there is a signed restriction

$$
              G(J)Y_D^l G(P)
      \ \ge\ G(q)\,G(m^l/q)\,G(P)\,P_1(d^l)P_2(d^l),\qquad
              \log J=O(\sqrt l).                                               \tag{7}
$$

At each site, once the complete local input, the **first** output label in $[q]$ and the local output pair letters are specified, there is at most one possible choice of the two other common output labels with nonzero matrix entry. Here and below signed restriction means one product of signed maps on the indicated input.

*Proof.* Use two disjoint copies of $D^l$. There are $2T$ rows and each vertex has degree $d^l$. Assign each left and right vertex independently a bin from $[8d^l]$. For any fixed edge, the probability of another edge agreeing at one of its endpoints and having both the same bins is at most $2(d^l-1)/(8d^l)<1/4$. Retain exactly $T$ good edges, discarding the others at the center. Every retained edge can be identified by either endpoint together with the other bin.

Give the retained graph a proper edge coloring with $q$ colors, each used on $T/q$ edges. For existence, its two vertex classes have equal size when isolated vertices are retained. Add edges with multiplicities between deficient vertices to make a $q$-regular bipartite multigraph. The two sums of deficiencies agree. A regular graph of positive degree of this kind has a perfect matching by counting degrees and applying Hall's theorem. Remove matchings in succession and then discard the added edges. To balance color sizes, if one color exceeds another by at least two, their alternating paths and even cycles include a path with one extra edge of the larger color. Interchange those colors there. This decreases the sum of squared class sizes. In the end the sizes are equal since $q$ divides $T$.

Copy each of the two bins to the other leaf using §3. Its old readers at the center and the corresponding leaf receive a new independent pair, truncated to $d^l$. The required full diagonal has size at most $P2^{O(\sqrt l)}$, paid by $G(P)$ and $G(J)$, including the two initial copies and rounding up by padding. For a good row all readers can now identify the edge. Give it its color and a bijective within-color index in $[m^l/q]\times[P]$. A reader with a bin combination not identifying a good edge maps it to zero. This realizes (7).

To check the local claim before summation over common inputs, fix one such input at a leaf, hence a vertex of its copy. For a given color at most one edge there can be output. It specifies the other bin that the reader must have appended. The retained private letter specifies the other appended coordinate. No multiple contributions occur for one input and one such choice. At the center the input already specifies the edge and both appended private coordinates are fixed by the output. This proves the sign and uniqueness assertions. $\square$
*Proof of Theorem 1.* For (2) take $a=\lceil n^{2/3}\rceil$ and divide the input into blocks of length $a$ with one possibly shorter final block. Start with a common register of size $d^{2a}$ paid for in copies. In (7) take $q=m^l$ in each block. The returned label of size $d^{2l}$ is available for reuse, keeping any unused factor of the register. Retain the colors and private letters permanently. Finally restrict the unused extra register to one value. The overhead in log copies is

$$
           2a\log d+O\big((1+n/a)\sqrt a\big)=O(n^{2/3}).
$$

For fixed local input, including all extra copy labels, and fixed final output, every successive working-register value is forced, if the entry is nonzero. This is induction using Lemma 4, since all the colors and private letters are retained. Thus at most one nonzero path in the matrix product contributes to that entry. Its coefficient is a sign. Expanding the input common diagonal as the copy index gives (1).

When $d=1$ the graph consists of a matching and one copy suffices. If $m>d>1$ take

$$
       q_l=m^{\lceil l\log_m d\rceil}.
$$

This is a divisor of $m^l$, is at least $d^l$, and $\log(m^l/q_l)\ge l\log(m/d)-\log m$. For all $l\ge l_0$ with fixed $l_0$, the latter is at least $\delta l$, where $\delta=\tfrac12\log(m/d)>0$. Keep the colors and private letters permanently and add the other common output $G(m^l/q_l)$ to the reusable register after each block.

In detail start with constant log capacity $C\ge 4(l_0+1)\log d$. At total length $s$ already processed, take the next length

$$
        l=\min\{n-s,\ \lfloor (C+\delta s)/(4\log d)\rfloor\}.
$$

Before a step the available dimension $K$ has $\log K\ge C+\delta s$, because all prior lengths were at least $l_0$. Thus $K\ge d^{2l}$. Pay for one extra binary common copy to restrict $G(2K)$ to $G(\lceil K/d^{2l}\rceil)G(d^{2l})$ if needed. Restore $K$ by a coordinate truncation after (7) and append the surplus. All splits are partial permutations, so the uniqueness argument above still holds. At the end keep all surplus labels and project the initial constant factor to one coordinate. Together the permanent and surplus labels have dimension exactly $m^n$. Each untruncated step increases $1+s$ at least geometrically, so the sum of the square roots of the lengths is $O(\sqrt n)$. This proves the asserted improvement. $\square$

For the eight-cycle the block can be simpler. At each coordinate use the parity bins of note M, §8.1, and the color $y-x\bmod 4$ in $\{0,1\}$. At a fixed vertex the two incident edges have distinct colors. For a fixed color the left word is a bijective index of size $4^l$. One can therefore apply the first schedule without a random choice or an edge-coloring algorithm.

## 6. Scope and references

Both signed formulae use exact identities before reduction modulo any characteristic. This statement concerns the displayed integral tensors. The lower bounds on ordinary tensor comparison in other notes are not automatically statements in finite characteristic. The integer sum construction and the control of the number of compatible local paths are separate ingredients. Dropping the latter can invalidate the small-entry assertion even if every individual block is signed.

- [M] Note M in this volume, in particular Lemmas 2 to 4 and §§6, 8.1. The underlying copying identity comes from [Arithmetic tensor geometry, Corollary 4.1](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L738-L790).
- [MMS] Kaisa Matomäki, James Maynard and Xuancheng Shao, [Vinogradov's theorem with almost equal summands](https://arxiv.org/pdf/1610.02017#page=1). Only a fixed exponent strictly between $11/20$ and one is needed.
- [CK] David G. Cantor and Erich Kaltofen, [On fast multiplication of polynomials over arbitrary algebras](https://kaltofen.math.ncsu.edu/bibliography/91/CaKa91.pdf). This is background for the arithmetic-complexity distinction in §2.
- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), the comparison problem. Exact signed restrictions are sufficient but not a requirement of the original question.
