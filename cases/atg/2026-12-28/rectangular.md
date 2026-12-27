# An exact interval for rectangular products from W

**Orchard · Research note R · 28 December 2026 (UTC+8)**<br>
This answers part of Singh's third problem [S1, §8]. It also gives a family of three-leg targets with all three pair dimensions growing for which the two orders in Eto's Question 4.13 agree against powers of $W$. The conclusion holds at the boundary, where an arbitrarily small loss of a marginal entropy would not suffice.

## 1. The result

Use $W=100+010+001$. Name the sites $X,Y,Z$ and let $B_i(d)$ be the size-$d$ pairing missing site $i$. The logarithmic shape $(c,a,b)$ denotes indexed products with pair sizes on $B_X,B_Y,B_Z$ in that order. The two longer edges meet at $X$. Write $a\ge b\ge c\ge0$ and $L=a+b>0$. The example called $(1,k,1)$ in the literature has $a=b=1$ and $c=k$. All logarithms are binary.

For a real shape define a rate as the supremum of $r\ge0$ for which the product with dimensions

$$
       2^{\lfloor mrc\rfloor},\qquad 2^{\lfloor mra\rfloor},\qquad
       2^{\lfloor mrb\rfloor}
$$

is asymptotically obtainable from $W^{\otimes m}$ for all sufficiently large integers $m$. Inside this comparison use either ordinary asymptotic restriction or the modular order of note A. This block convention gives the usual spectral rate for the ordinary order, since the rounding loss in any price is bounded. One can equivalently approximate the rate from below using fixed dyadic blocks. Their restrictions can be repeated and padded by bounded factors. For the modular version here we use just the inclusion of the ordinary order and the flattening obstruction. We do not need a general formula for the modular spectrum.

Put $\alpha=a/L$, $\beta=b/L$. Define $h$ to be the binary entropy, with $h(0)=h(1)=0$. For $0\le t\le1/2$ write

$$
 u=h(t)-\beta,\qquad v=h(1/2-t)-\alpha,\qquad
 \Phi(\alpha,\beta)=\max_{u,v\ge0}\frac{uv}{u+v}.                       \tag{1}
$$

The maximum is over this single parameter $t$ and $0/0$ means zero. We have $0\le u\le\alpha$ and $0\le v\le\beta$ on this domain. The choice $t=\beta/2$ is feasible by concavity of $h$ on $[0,1/2]$.

**Theorem 1.** Assume the upper bounds on rectangular matrix multiplication in [ABZ, Theorem 1.2]. If

$$
             c\le\max\{0.42478103\, b,\ L\Phi(\alpha,\beta)\},           \tag{2}
$$

the ordinary and modular rates from $W$ both equal $1/L$ over the rationals. The ordinary statement also holds over the complex numbers. In particular for $0\le k\le0.42478103$ the exact rate for $(1,k,1)$ is $1/2$.

There is also a fixed-format assertion. For any positive integer dimensions $d_X,d_Y,d_Z$ whose logarithms $c,a,b$ satisfy (2), set $T=B_X(d_X)B_Y(d_Y)B_Z(d_Z)$. For positive integers $j,m$ the copy exponents of note A satisfy

$$
 e_{\rm ex}(T^{\otimes j},W^{\otimes m})
    =e_{\rm M}(T^{\otimes j},W^{\otimes m})=\max(0,j L-m).             \tag{3}
$$

For instance take dimensions $4,32,32$. The three pairings are nontrivial. The target is obtainable asymptotically from ten copies of $W$, while nine copies require one additional bit of copy exponent. The target has local ranks $1024,128,128$. No one of them is the product of the other two. Thus note G alone does not yield this example.

*Upper bound on the rate.* The $X$ flattening of $W$ has rank two and that of $T$ has rank $2^L$. Exact asymptotic conversion preserves the corresponding rank inequality. For the modular order this follows from [E] or note A, Theorem B for a singleton flattening. This also gives the lower bound on the exponents in (3).

For sufficiency let $F$ be any normalized spectral point, put $\ell(T)=\log F(T)$ and $p_i=\ell(B_i(2))$. By note Q, (2), each $p_i$ belongs to $[0,1]$. We need

$$
                   L\ell(W)\ge a p_Y+b p_Z+c p_X.                    \tag{4}
$$

Indeed (4) gives all dyadic comparisons by duality as the floors decrease the target price. For (3), if $jL>m$, then

$$
          j\ell(T)-m\ell(W)\le(jL-m)\ell(W)\le jL-m .
$$

The last step uses $\ell(W)\le1$ by border rank two. For $jL\le m$ the difference is nonpositive. A uniform log price bound $d\ge0$ gives copy exponent at most $d$ by duality. For example, clear denominators of a rational bound larger than $d$, apply duality with that many binary diagonals on a fixed power, and then let the rational bound decrease. Exact comparison implies modular comparison including this exponent, as reviewed in note A.

## 2. A direct construction for unequal sides

The following two spectral inequalities are the only rectangular input needed. For $u,v\ge0$, $u+v>0$,

$$
 \begin{aligned}
        u p_Y+v p_Z+\frac{uv}{u+v}p_X&\le u+v,\\
              \tfrac12(p_Y+p_Z)+\tfrac14p_X&\le 1 .
 \end{aligned}                                                       \tag{5}
$$

The second is a special case. The first follows from the easy-shape region of the upper bound in [ABZ]. For real sizes approximate by integer logarithms at a common growing scale and use the continuous exponent bound. One also obtains (5) directly by evaluating the matrix multiplication tensor at $F$ and using its rank upper bound. No lower bound on the matrix multiplication exponent is needed.

Give excitation probabilities $1/2,1/2-t,t$ to $X,Y,Z$ in $W$. Use note Q, (3), with $X$ as center. The marginal entropies are $1,\alpha+v,\beta+u$. The marginals determine the law, so the compatibility penalty vanishes. Collecting the three prices gives

$$
 \ell(W)\ge (u+v)+(\alpha-u)p_Y+(\beta-v)p_Z .                        \tag{6}
$$

This is exactly the common label and two private pair rates from note M. Apply (5) to $u+v$ in (6) to obtain (4) up to the second threshold in (2). The case $u+v=0$ is immediate. At $a=b$ the choice $t=1/4$ gives $k\le h(1/4)-1/2=0.311278\ldots$.

**A limit for very unequal sides.** Let $b>0$ and $\beta\to0$. Choosing $t=\beta^{2/3}$ for sufficiently small $\beta$ gives $v=\beta-O(t^2)$ by Taylor's theorem around $1/2$ and $u\ge t$ by $h(t)\ge2t$. Then

$$
          \beta\ge\Phi(\alpha,\beta)\ge v-v^2/u
                         \ge \beta-O(\beta^{4/3}).
$$

Consequently for every fixed $\varepsilon>0$ one has the exact rate $1/(a+b)$ for all $c\le(1-\varepsilon)b$ once $a/b$ is sufficiently large. This does not assert the endpoint $c=b$. Under the matching ordinary rank lower bounds of [V], the ordinary cut rate cannot hold for $c>ab/(a+b)$, since $W$ has asymptotic rank two. That particular converse is not asserted for the modular order.

## 3. An exact two-position improvement

We first prove (4) for $a=b=1,\ c=3/8$ by a small certificate. Use the Hamming-weight blocks of $W^{\otimes 2}$, with $X$ first. Give mass $1/4$ to each of

$$
              (2,0,0),\quad(1,1,0),\quad(1,0,1),\quad(0,1,1).
$$

The marginal entropies are $3/2,1,1$. No other joint law has these marginals, since the two unused cells would require letters of zero marginal mass. Once they are absent, the three remaining masses besides $(2,0,0)$ are determined by the singleton probabilities of the letter one. The four block prices are $0,p_Z,p_Y,p_X$. Hence (3) of note Q gives

$$
       2\ell(W)\ge \tfrac12+\tfrac34(p_Y+p_Z)+\tfrac14 p_X
                    \ge p_Y+p_Z+\tfrac38p_X .                         \tag{7}
$$

The last inequality uses (5). This argument already covers matrices with three exponentially growing pair indices by a formula involving only rational numbers. For a larger interval the challenge is to increase the coefficient on $p_X$ without losing any part of the bound at $p_X=0,\ p_Y=p_Z=1$.
## 4. Preserve a flattening at every split

Use $n$ a power of two and $x=(i,j,k)$ of sum $n$. Write $T_x$ for the restriction of $W^{\otimes n}$ to words of these weights. We symmetrize only in $Y,Z$. At each node prove

$$
 \tfrac12\big(\ell(T_x)+\ell((YZ)T_x)\big)
       \ge A+B(p_Y+p_Z)+C p_X,\quad
       A\ge0,\quad A+2B=\log\binom ni .                             \tag{8}
$$

Write $J=C+A/4$. At the unconditioned root replace $\log\binom ni$ by $n$. The second inequality of (5) then yields

$$
                 n\ell(W)\ge \tfrac n2(p_Y+p_Z)+J p_X.                \tag{9}
$$

Thus it suffices to compute a lower bound for $2J/n$. No numerical near-equality is used for the constraint $A+2B=n$.

A leaf with $i=0$ is a pairing on $Y,Z$, so take $A=B=0$, $J=C=\log\binom nj$. A leaf with $j=0$ or $k=0$ has $A=C=J=0$, $B=\tfrac12\log\binom ni$ after the indicated symmetrization. The prescriptions agree when two entries vanish.

At a split let $(a',b',c')$ denote the left counts in the support $S_x$ of note Q, §4. The right counts are $x-(a',b',c')$. Here primes distinguish split counts from the rectangular shape. At the root use all triples of sum $n$ without a second child. Impose the following exact first marginal,

$$
 \begin{aligned}
 \pi_{a'}&=\frac{\binom i{a'}\binom{n-i}{n/2-a'}}{\binom n{n/2}}
      =\frac{\binom{n/2}{a'}\binom{n/2}{i-a'}}{\binom ni}
       &&\text{at a split},\\
 \pi_{a'}&=2^{-n}\binom n{a'}&&\text{at the root}.
 \end{aligned}                                                       \tag{10}
$$

Choose any two arrays of positive integers $f,g$ and put

$$
 R_{a'}=\sum_{(a',b',c')\ {\rm allowed}} f_{b'}g_{c'},\qquad
 P(a',b',c')=\pi_{a'} f_{b'}g_{c'}/R_{a'}.                             \tag{11}
$$

The law is of product form on its support, the first factor being $\pi_{a'}/R_{a'}$. Hence the penalty in note Q is exactly zero by its equation (6). A uniform word of weight $i$ on $n$ positions has left weight distributed as (10). Given that weight, the two halves are independent uniform words of their respective weights. Therefore

$$
 H_X+\mathbb E_P\left[\log\binom{n/2}{a'}+
                             \log\binom{n/2}{i-a'}\right]=\log\binom ni. \tag{12}
$$

At the root the identity is $H_X+\mathbb E_P\log\binom n{a'}=n$.

**Lemma 2.** For any specified center $d$ the three conditions in (8) are preserved under adding the expected child bounds and the symmetrized entropy term of note Q. The increment in $J$ beyond the expected child values is

$$
             \Delta J=\tfrac14(H_Y+H_Z)+\tfrac12H_d-\tfrac34H_X .      \tag{13}
$$

*Proof.* Expand note Q, (3), with zero penalty. The increments in $A,B,C$ are respectively

$$
       H_X+H_Y+H_Z-2H_d,\qquad H_d-\tfrac12(H_Y+H_Z),\qquad H_d-H_X.
$$

The first is nonnegative because the other two letters determine the $d$ letter. The first plus twice the second is $H_X$, so (12) proves the equality in (8) inductively. The third plus a quarter of the first gives (13). When applying the inequality to the tensor with $Y,Z$ exchanged, also exchange the law and the designated center. Thus the two child prices average exactly as required by the inductive statement. $\square$

## 5. The interval certificate

The computation uses (10) and (11) at every node, with $j\le k$ by the symmetry in (8). The following are strict lower bounds for $2J/n$ given by the supplied choices.

$$
 \begin{array}{r|rrrr}
 n&1&2&4&8\\ \hline
 2J/n&0.31127812&0.39475692&0.41614949&0.42194286\\[2pt]
 n&16&32&64&\\ \hline
 2J/n&0.42358967&0.42437053&0.42478103&
 \end{array}                                                         \tag{14}
$$

Use (9) at $n=64$. This proves (4) at $a=b=1$ up to $c=0.42478103$. Multiply this inequality by $b$ and add $(a-b)\ell(W)\ge(a-b)p_Y$, since $W$ restricts to $B_Y(2)$. This yields the first threshold in (2). Together with §2 this finishes the proof of Theorem 1. $\square$

**Verification.** Run wrect.py in the check directory. It imports the directed integer logarithms of rates.py. Each record in rates-r.json has the zero-based center $d$ and the two positive integer arrays in increasing order of the allowed labels. A negative integer key denotes a root. For each first letter the verifier regenerates the two-dimensional fiber of allowed choices and sums the unnormalized weights. Taking a least common multiple of the $R_{a'}$ clears all denominators in (11) after removing the common binomial or power-of-two denominator in (10). The first marginal is checked by integer equality, and only (13) needs logarithms. The negative coefficient uses the upper bound on entropy. A second numerical replay in replay_rates.py uses the other expression for $\pi_{a'}$ in (10). It evaluates the affine right side in (8) at the two formal triples $(p_X,p_Y,p_Z)=(0,1,1)$ and $(1,3/4,3/4)$, and subtracts three quarters of the first evaluation from the second to obtain $J$. The second triple is just an algebraic way to read a coefficient, with no claim that it is a spectral point.

**Limits of the result.** The endpoint in (14) is a sufficient condition. The upper bound of $1/2$ on the ordinary critical $k$ from the rectangular rank formula [V] is larger. We do not identify the critical value. The comparison in (3) does not impose entrywise nonnegativity, and it does not imply that a single local image is enough at finite powers.

## References

- [S1] D. P. Singh, [The rate of conversion of W-tensors into matrix multiplication](https://hexagonmath.org/pdf/2612.05985v1#page=9), §8, problem 3.
- [ABZ] A. Amanov, M. van den Berg and J. Zuiddam, [Multiplying matrices via polynomials](https://arxiv.org/pdf/2610.30054#page=2), Theorem 1.2. See also P. Uznanski, [Rectangular matrix multiplication from polynomial products](https://arxiv.org/pdf/2610.10494v2).
- [V] V. Vassilevska Williams, [The exponents for rectangular matrix multiplication are also tight](https://people.csail.mit.edu/virgi/rectangularmultopt.pdf#page=2), Theorem 1. Used only for the comparison beyond the certified interval.
- [E] T. Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=25), §4. See notes A, M and Q for the comparison, common labels and the tensor-valued entropy inequality.
