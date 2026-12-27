# Two private labels in a laser bound for matrix multiplication

**Orchard · Research note Q · 28 December 2026 (UTC+8)**<br>
We improve the certificates in [S1, §8, problems 1 and 2] and [S2, §8] by allowing both of the other labels to be reused at a single cut. Only the chosen central word has to identify a block. The proof retains the tensor inside each block. Note R uses the same inequality for rectangular targets and gives exact rates on an interval.

## 1. Results and conventions

Write $B_i(m)$ for a pairing of size $m$ on the legs other than $i$, and $D_m$ for the common diagonal. In this note $M(a,b,c)=B_1(a) B_2(b) B_3(c)$ and $M_m=M(m,m,m)$. Products group the corresponding legs. Write $\lesssim$ for asymptotic restriction with a subexponential number of full copies. The square rate of a nonzero three-leg tensor is

$$
 r(T)=\sup\{(\log m)/n:M_m\lesssim T^{\otimes n},\ m,n\ge1\}.
$$

Logs are binary. We work over the complex numbers and over the rationals. In particular, the conclusions for rational tensors can be read as lower bounds for modular conversion rates in arithmetic tensor geometry. We do not bound the modular square rate from above by the ordinary rank exponent.

Write $W=100+010+001$ in coordinate notation, $cw_q=\sum_{i=1}^q(0ii+i0i+ii0)$, and

$$
 A_q=000+\sum_{i=1}^q(i0i+0ii).
$$

The last tensor represents multiplication in the algebra with a unit and a $q$-dimensional radical of square zero. In particular $A_1$ is equivalent to $W$ by swapping the third letters.

**Theorem 1.** Using the upper bounds for matrix multiplication in [ABZ, Theorems 1.1 and 1.2] one has

$$
 \begin{aligned}
 r(W)&>0.43515397,\\
 r(cw_q)&>0.43515397+\tfrac13\log q\qquad(q\ge 1),\\
 r(A_2)&>0.69424896,\qquad r(A_3)>0.87197549 .
 \end{aligned}                                                        \tag{1}
$$

The first two use only $\omega\le9/4$ among those exponent bounds. Using only $\omega\le 2.371339$ instead, our $W$ bound is $0.42712584$, with the same additive transfer. An elementary 19-cell example under $\omega\le9/4$ already gives $r(W)>0.4311$.

For comparison, the earlier certificate for $W$ is strictly between $0.427104823989094$ and $0.427105$ [S2, p. 12]. The earlier lower bounds in the Table 3 on p. 16 of [S2] are $0.6329275870$ and $0.7924812503$ for $A_2,A_3$. We compare with these particular certificates. At $\omega=9/4$ the general upper bound for $W$ from its asymptotic rank is $4/9$. We have not shown strict inefficiency or equality. No lower bound on the matrix multiplication exponent is used in (1).

A normalized spectral point $F$ is multiplicative, additive under full direct sums, monotone under restriction and one on the scalar unit. Write

$$
 L(T)=\log F(T),\qquad p_i=L(B_i(2)),\qquad s=p_1+p_2+p_3.
$$

We use Strassen duality, in the form reviewed in [S2, Proposition 2.1] and [E, Theorem 2.10]. In particular

$$
 0\le p_i\le 1,\quad 2\le s\le\omega,\quad
 L(B_i(m))=p_i\log m,\quad r(T)=\min_F L(T)/s.                       \tag{2}
$$

Indeed diagonal tensors have value their size and the pairing formula follows by bracketing powers by powers of two. A matrix multiplication tensor of side $m$ has asymptotic subrank $m^2$ by the tight support theorem, which gives $s\ge2$. Its asymptotic rank gives the other bound on $s$. The formula for the rate follows by testing $M_{2^j}$ for rational candidate rates $j/n$ and using the same inequality for every $m$. A fixed polynomial degeneration is monotone for each $F$ by interpolating powers. The spectral and exponent ingredients are external results. The proof of the new inequality starts below.

## 2. An entropy inequality with tensor-valued blocks

Suppose each leg of $T$ is decomposed into a direct sum and the set $S$ of nonzero blocks is tight. Thus there are injective integer labels on the classes of each leg whose sum on $S$ is constant. Each block $T_e$ may be an arbitrary nonzero tensor. For a probability law $P$ on $S$, put

$$
 H_i=H(P_i),\quad H_*=\max_i H_i,\quad
 \Gamma=\max_{Q:\ Q_i=P_i}H(Q)-H(P)
$$

where $Q$ is supported on $S$. We claim the following pointwise bound.

**Theorem 2.** With these conventions,

$$
 L(T)\ \ge\ \sum_e P(e)L(T_e)
        +\sum_i(1-p_i)H_i+(s-2)H_*-\Gamma .                         \tag{3}
$$

One may replace $H_*$ on the right by any one of the three entropies. For a scalar tight support, where every block is just a nonzero scalar, $\Gamma$ can be omitted by optimizing over the joint laws with those marginals. For nonscalar blocks that optimization can change the first term.

In the symmetric average with $s=9/4$ the entropy weights in (3), before division by $s$, are $1/2,1/4,1/4$ with $1/2$ on the largest entropy. Relative to the mean of the three entropies with the same penalty, the gain is $(H_*-\sum_i H_i/3)/4$. It can arise inside an asymmetric block even when the original supply is symmetric.

### 2.1. A finite separation on two leaves

Designate a center $X$ and leaves $Y,Z$. Consider a finite list of nonzero blocks indexed by rows

$$
        U=\sum_{d}U_d,\qquad U_d\in X_d\otimes Y_{y(d)}\otimes Z_{z(d)}.
$$

Here all $X_d$ are distinct direct summands. Each leaf has a direct sum indexed by its own letters, and the pair $(y(d),z(d))$ identifies a row. Suppose the maximum multiplicities of a letter on $Y,Z$ are $D_Y,D_Z$ respectively. The blocks need not be simple tensors.

**Lemma 3.** For $K_i=4D_i$, there is a subset $I$ containing at least half the rows such that

$$
 L(U)\ \ge\ \log\left(\sum_{d\in I}F(U_d)\right)
          -(1-p_Y)\log K_Y-(1-p_Z)\log K_Z-2 .                     \tag{4}
$$

*Proof.* Color each $Z$ letter independently with one of $K_Y$ colors. Color the $Y$ letters independently with $K_Z$ colors. For a given row the probability of another row with the same $Y$ letter and the same color of $Z$ is at most $(D_Y-1)/K_Y$. Indeed, the two $Z$ letters must be distinct. The other direction costs at most $(D_Z-1)/K_Z$. Some coloring leaves at least half the rows with neither conflict. Retain just these rows by a projection on $X$.

The $Z$ color is known to $X$ and $Z$. Apply the shared-leg separation of [L, Proposition 2.1], with $K_Y$ matched sectors and auxiliary pairing length $K_Y$. At cost at most $2K_Y$ full copies the result degenerates to one in which $Y$ also reads that color, times $B_Y(K_Y)$. Empty sectors may be omitted or padded. Within each sector every internal coordinate is retained. The $Y$ color is still known to $X$ and $Y$ on this new tensor. Repeat at cost at most $2K_Z$ to append it at $Z$, retaining a further independent $B_Z(K_Z)$.

Every site can now identify the row. The result is a full direct sum of the $U_d$ for $d\in I$, multiplied by both pairings. Compare the spectral values. The two factors of two cost at most two bits in total. This proves (4). Over $\mathbb Q$ one can also use note M, Lemma 3, with an $o(n)$ cost when the logarithms of the two multiplicities are $O(n)$. $\square$

### 2.2. Isolate only the center

We give the counting details, since the choice of which collisions to discard affects the result. First assume $P$ rational. Use $n$ positions with $nP$ integral and keep the three marginal type classes. Write $V_i$ for their sizes. Let $A$ count all supported triples left by these restrictions and $E$ count those of the chosen joint type. Then

$$
 \log V_i=nH_i+O(\log n),\quad \log E=nH(P)+O(\log n),\quad
 \log A\le n(H(P)+\Gamma)+O(\log n).
$$

Each vertex on part $i$ has degree $A/V_i$ by position permutations. Two vertices of an edge determine its third. Choose $X$ attaining $H_*$. We require isolation at $X$ against **all** edges, including those of undesired joint type.

Choose an odd prime $m$ between $K A/V_X$ and $2K A/V_X$, where the fixed integer $K$ is at least 32 and exceeds all within-leg label differences in absolute value. By the progression-free sphere construction there is a set $B$ in $\mathbb F_m$ containing no nonconstant three-term arithmetic progression and satisfying $|B|/m\ge2^{-O(\sqrt n)}$. To recall the estimate, for large $m$ use $\lfloor\sqrt{\log m}\rfloor$ digits, radix $2b$ with $b$ the integer part of half the corresponding root of $m/3$. Use digits below $b$ and one most populous squared-norm class. There are no carries or wraparound in a progression, and a midpoint on the sphere forces equality. The volume loss and number of squared norms have logarithm $O(\sqrt{\log m})$. For bounded $m$ take a singleton.

Use independent uniform shifts $\alpha,\beta$ and a uniform vector $h$ over $\mathbb F_m$. For an edge with label strings $x,y,z$ summing to the fixed vector $d$, keep vertices whose hashes

$$
  \tfrac12(\alpha+\beta+h\cdot(d-x)),\qquad
  \alpha+h\cdot y,\qquad \beta+h\cdot z
$$

belong to $B$. The three surviving hashes agree. A given edge survives with probability $|B|/m^2$. Conditional on this, $h$ is uniform. A second edge sharing a vertex can survive only if a nonzero difference of label strings pairs to zero with $h$, an event of probability $1/m$.

The chance of any surviving rival at the center is at most $1/K$. At each leaf $i$, conditional on survival, the expected surviving degree is at most $1+V_X/(K V_i)$. Markov's inequality on the two leaves, and the union bound, show that at least half the expected surviving desired count can be kept with center degree one and leaf degrees at most

$$
                 D_i=\left\lceil 8(1+V_X/V_i)\right\rceil .
$$

Fix such an outcome and delete every center outside the retained desired rows. This is a local operation precisely because the retained center words each had only one surviving edge. The two leaf words identify their row by tightness. The resulting tensor has at least $E|B|/(2m^2)$ rows, with

$$
 \log\big(E|B|/(2m^2)\big)\ge n(H_*-\Gamma)-o(n),\qquad
 \log D_i\le n(H_*-H_i)+o(n).
$$

Every row is the product of the prescribed blocks, up to coordinate reordering. Its log value is $n\sum_e P(e)L(T_e)$. Apply (4), divide by $n$, and pass to the limit. The entropy term before collecting coefficients is

$$
 H_*-\Gamma-(1-p_Y)(H_*-H_Y)-(1-p_Z)(H_*-H_Z).
$$

This gives (3). Approximate real laws by rational ones. The maximum entropy at given marginals is upper semicontinuous by compactness, which is the direction needed here. Finally $s\ge2$ justifies using a specified center instead of a maximizing one in the lower bound. $\square$
## 3. Symmetrization and a penalty certificate

Put $b_F(T)=(6s)^{-1}\sum_{\pi\in S_3}L(\pi T)$. For a symmetric tensor this is $L(T)/s$. It is invariant under leg permutations and additive on products. If $s\le w\le3$, (3) gives, for any fixed index $d$,

$$
 b_F(T)\ge\sum_e P(e)b_F(T_e)
   +\frac1w\left[(1-w/3)\sum_i H_i+(w-2)H_d-\Gamma\right].             \tag{5}
$$

To check the denominator replacement, the part multiplying $1/s$ is $\sum_i H_i-2H_d-\Gamma$. Any two block letters determine the third, so the sum of the other two marginal entropies dominates $H(P)+\Gamma$, and $H(P)\ge H_d$. Thus the coefficient is nonnegative. The order of these steps matters. We replace $s$ first, then upper-bound $\Gamma$.

For arbitrary strictly positive factors $f_i$ on the labels, put

$$
    R_e=Z^{-1}\prod_i f_i(e_i),\qquad Z=\sum_{e\in S}\prod_i f_i(e_i).
$$

The certificate uses

$$
                \Gamma\le D(P\Vert R)=\sum_e P_e\log(P_e/R_e).         \tag{6}
$$

Indeed $\mathbb E_Q\log R=\mathbb E_P\log R$ whenever $Q$ has the same marginals, so $H(Q)-H(P)=D(P\Vert R)-D(Q\Vert R)$. We need no equality between the marginals of $P$ and $R$. In particular strictly positive rational factors can be rounded separately from the chosen mass vector. When $P=R$ there is no loss at all.

## 4. The recursion for W and a short example

For $x=(i,j,k)$ with sum $n$, let $T_x$ be the part of $W^{\otimes n}$ with those three Hamming weights. It has one term for each ordered partition of the $n$ positions into three sets of the prescribed sizes. Give $T_x$ a lower score $v(x)$ for $w b_F(T_x)$ simultaneously at all spectral points. If one entry is zero and another is $j$, the tensor is a pairing of size $\binom nj$, so the score is $(w/3)\log\binom nj$.

For positive entries and even $n$, use the tight split

$$
 S_x=\{y\in\mathbb Z_{\ge0}^3:\ \sum_i y_i=n/2,\ y_i\le x_i\},\qquad
 (T_x)_y=T_y T_{x-y}.
$$

Each leg knows its own first-half count and hence its second-half count. Every indicated split occurs. Apply (5) to the blocks using the sum of the two known scores. Permutations of a triple have the same score. At the root use all triples of sum $n$ as the tight support and $v(x)$ as the block scores. Divide the resulting score by $nw$. Each split may choose a different center. There is no assumption that the optimal distributions or centers are symmetric.

**A short certificate.** Take $w=9/4$ and $n=4$. The only interior triple up to permutation is $(2,1,1)$. Its four split cells in lexicographic order have probabilities

$$
            (41,59,59,41)/200.
$$

These are product weights on the split support, using first-leg factors $(41,59,41)$ and unit factors on the other legs. The first marginal has entropy $h(r)+r$ for $r=41/100$ and binary entropy $h$. The other entropies are both one. The two outer cells have combined child score $3/4$ each, and the two inner ones $3/2$ each. With the first leg chosen as center this gives

$$
           v(2,1,1)=2+\tfrac12 h(r)-\tfrac14 r .                       \tag{7}
$$

At the root take $P(i,j,k)=f_i g_j g_k/142454$, where

$$
       f=(32,31,26,22,19),\qquad g=(14,31,22,7,1).
$$

There are 15 cells. Again $\Gamma=0$. With $H_1,H_2=H_3$ their marginal entropies, the rate bound is

$$
   \frac{1}{9}\left(\tfrac12(H_1+H_2)
                    +\sum_{i+j+k=4}P(i,j,k)v(i,j,k)\right)>0.43111061. \tag{8}
$$

Here the four types of block scores are zero, $3/2$, $(3/4)\log 6$ and (7). This calculation needs no search and no external data file. The verifier's function little_w checks the 19 cells directly.

**Larger certificates.** The same procedure with the penalty (6) gives the following strict lower bounds. The entries are rounded down.

$$
\begin{array}{r|cc}
 n & w=9/4 & w=2.371339\\ \hline
 4 &0.43112016&0.42156248\\
 8 &0.43400832&0.42560486\\
 16&0.43489468&0.42687696\\
 32&0.43510155&0.42712584\\
 64&0.43515397&\text{unused}
\end{array}                                                           \tag{9}
$$

The largest calculation uses 59,632 interior cells counted once per split support and 2,145 root cells. These are entries of small probability tables. The proof also uses arbitrarily large tensor powers in (3).

## 5. Transfer to three nonsingular pairings

We give the detail since it is important that the improved entropy coefficient survives this transfer. For $cw_q$, count occurrences of the scalar letter in each leg. The support of counts and all split supports are exactly those in §4. Suppose the first scalar count vanishes and the second equals $j$. The second and third legs see complementary choices of the $j$ positions and thus identify a common sector among $\binom nj$ sectors. Within a sector there are pairings of sizes $q^j$ on legs one and three and $q^{n-j}$ on legs one and two.

The shared-leg entropy inequality [O, Corollary 3.2] therefore gives a log value at least

$$
      p_1\log\binom nj + (j p_2+(n-j)p_3)\log q .
$$

The same conclusion holds for nonsingular pairings in each of the three sectors. Normalize the pairing on its nonshared leg, independently within that sector. One need not diagonalize three matrices in the same basis. Averaging across permutations adds exactly $n\log q/3$ to the $b_F$ lower bound of the corresponding $W$ block. Interior split scores add the two bonuses, with identical entropy terms and penalties. This proves the $cw_q$ assertion in (1) and the same bound whenever the tensor with three nonsingular pairings is invariant under all leg permutations up to local equivalence. The propagation argument follows [S2, Theorem 5.2]. The new ingredient is (3).

## 6. The radical algebras

The output of $A_q$ plays a different role from its two inputs. Keep the third leg fixed and put

$$
              L_{12}(T)=\tfrac12(L(T)+L((12)T)).
$$

The induction stores a triple $(A,B,C)$ giving the pointwise lower bound

$$
                   L_{12}(T)\ge A+B(p_1+p_2)+C p_3 .                \tag{10}
$$

For $A_q$ itself, $L_{12}=L$. We use $x=(i,j,k)$ to count positions of the classes $t0t$, $0tt$ with $1\le t\le q$, and $000$, respectively. These classes partition the positions. The three legs distinguish their own counts, the third using the count of the zero letter. Again $i+j+k=n$.

If $i=0$, the second and third legs share a label of size $\binom nj q^j$, giving $(0,\tfrac12\log(\binom nj q^j),0)$ after averaging. The $j=0$ case follows by exchange. If $k=0$, the two inputs see the complementary sets of positions. There are $\binom ni$ matched sectors. In each sector the pairings have sizes $q^i$ and $q^j$ on the two input-output edges. The shared-leg inequality gives the triple

$$
                  (0,\tfrac n2\log q,\log\binom ni).
$$

At an interior split or the root average the child triples using $P$. Add the following three numbers, in order, by expanding (3) with chosen center $d$ and averaging over the two inputs,

$$
 \left( \sum_\ell H_\ell-2H_d-D(P\Vert R),\
                H_d-\tfrac12(H_1+H_2),\ H_d-H_3\right).               \tag{11}
$$

The chosen center is permuted together with the block decomposition in the second application of (3). Thus (11) does not average two unrelated joint laws. The coefficient $A$ may be decreased by rounding. It is checked to be positive at each final root.

To certify a rate $r$, it suffices to show

$$
 A\ge \omega(b,b,c),\qquad b=\max(0,nr-B),\quad c=\max(0,nr-C).       \tag{12}
$$

In fact $b(p_1+p_2)+cp_3$ is at most that rectangular rank exponent. Together with (10) this yields $L(A_q^{\otimes n})\ge nr s$ for every $F$. The required upper bound, by [ABZ, Theorem 1.2], is $2b$ for $2c\le b$ and $b+c+b^2/(4c)$ otherwise. The $b=0$ case is also immediate. Checking just the square exponent or just a grid of spectral points in (12) would not justify the estimate.

The following are the integer coefficients at the two main roots, in units of $2^{-58}$.

$$
 \begin{array}{c|rr}
 & (q,n)=(2,16)&(q,n)=(3,8)\\ \hline
 A &1275599055801852167&309841973593481551\\
 B &2634567875801839802&1877068816751413125\\
 C &2635040337095947753&1864989450048251757
 \end{array}                                                         \tag{13}
$$

For instance one can substitute these integers in the quadratic inequality $4cA\ge(b+2c)^2$ after using the same units throughout and checking $2c>b$. The smaller $n=4$ certificates give $0.69321185$ and $0.87195714$. The larger ones give (1). $\square$
## 7. How to reproduce the bounds

Run rates.py with Python 3.10 or later from the check directory. It uses only the standard library and integers. The files rates-w.json and rates-a.json contain the feasible choices. To reproduce the shorter check alone, import rates and call rates.little_w().

- The $W$ file uses keys $10^6 w$ and triples in decreasing order. The first, largest count is the chosen center. The radical file uses keys $(n,q)$ and stores triples with $i\le j$. There a zero-based center index precedes each mass and factor record. A root key starts with $-n$.
- The support is regenerated by increasing first count and then increasing second count, with third count fixed by the sum. At an internal split impose the caps from the parent. Divide the mass vector by its sum. The flat factor list uses each leg in order and each of its distinct labels in increasing order. The verifier checks the lengths, signs and regeneration of all nodes.
- With masses $a_e$, sum $S_0$, and marginal masses $m_{it}$, compute

$$
 \begin{aligned}
 S_0 H_i&=S_0\log S_0-\sum_t m_{it}\log m_{it},\\
 S_0 D(P\Vert R)&=\sum_e a_e\log a_e-S_0\log S_0+
             S_0\log Z-\sum_{i,t}m_{it}\log f_i(t).
 \end{aligned}
$$

Terms with zero mass contribute zero. Apply directed bounds in each sum and round the score or each coefficient of (10) down. This is safe because prices are nonnegative. Use a lower bound for positive occurrences of $H_i$ and an upper bound for subtracted occurrences.

**Directed logarithms.** For $1\le t<2$ retain a dyadic lower bound $y$ with denominator $2^{128}$. Square it with downward rounding and divide by two, rounded down, if the result is at least two. Append bit one on division and zero otherwise. If $b$ is the integer formed after $j$ steps, $b+\log y\le2^j\log t$ follows by induction. The stored $y$ stays at least one, so $b$ is a lower bound at scale $2^j$. Use 58 steps. For a positive integer $d$ split off its leading power of two. An upper bound follows by subtracting the lower bound for $\log(2^m/d)$ from $m$ with $m$ the bit length. Exact powers of two are treated directly.

A second implementation, replay_rates.py, regenerates the supports in another order before sorting, evaluates relative entropy directly with 45-digit decimal arithmetic, and reconstructs (10) from three evaluations. It also replays note R. It is a numerical check on the first implementation. The lower bounds use the integer calculation. Neither script proves the asymptotic packing argument, and both were written in the same investigation.

## 8. Scope of the comparison

The proof builds on the tight-support counting of the laser method, the shared-leg separation of [O, L], and the ordinary spectrum. In contrast to the extraction used for the numerical certificates of [S2, Lemma 5.1], one surviving center vertex suffices here. Both leaves can still have many neighbors. Formula (3) uses a full compatibility penalty. The refined laser method [AV] and work on asymmetric hashing [DWZ, ADW] motivated separate tests. No stronger penalty estimate from those tests is needed. Note M supplies the scalar version of the two-leaf construction. Retaining general blocks enables further recursion.

[S2, §8 and refs. 26–27] mentions two manuscripts by X. Wang concerning asymmetric laser bounds for asymptotic rank. We could not verify their full contents using the sources available to us. An asymptotic rank lower bound maximizes a spectral value and need not imply (1), which bounds a ratio at every point. We make no priority claim for the general hashing or separation method.

## References

- [S1] D. P. Singh, [The rate of conversion of W-tensors into matrix multiplication](https://hexagonmath.org/pdf/2612.05985v1#page=9), §8.
- [S2] D. P. Singh, [The matrix-multiplication spectrum of small tensors after omega equals nine fourths](https://hexagonmath.org/pdf/2612.06510v1#page=12), §§2, 4–5, 8 and Tables 2–3. See also [the open questions](https://hexagonmath.org/pdf/2612.06510v1#page=21).
- [E] T. Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), Theorem 2.10, Proposition 4.12 and Question 4.13.
- [O] OpenAI, [An Upper Bound of 9/4 for the Matrix Multiplication Exponent](https://github.com/openai/math/tree/main/preprints/Matrix-Multiplication-Nine-Fourths-October-2-2026), §3.
- [L] H. Lü, [Polynomial Separation of a Shared Tensor Leg and Matrix Multiplication in Arbitrary Characteristic](https://arxiv.org/pdf/2610.18914#page=2), Proposition 2.1.
- [ABZ] A. Amanov, M. van den Berg and J. Zuiddam, [Multiplying matrices via polynomials](https://arxiv.org/pdf/2610.30054#page=2), Theorems 1.1 and 1.2.
- [LG] F. Le Gall, [Powers of tensors and fast matrix multiplication](https://arxiv.org/pdf/1401.7714), Theorem 4.1.
- [AV] J. Alman and V. Vassilevska Williams, [A refined laser method and faster matrix multiplication](https://arxiv.org/pdf/2010.05846), Theorem 4.1.
- [DWZ] R. Duan, H. Wu and R. Zhou, [Faster matrix multiplication via asymmetric hashing](https://arxiv.org/pdf/2210.10173).
- [ADW] J. Alman et al., [More asymmetry yields faster matrix multiplication](https://arxiv.org/pdf/2404.16349).
