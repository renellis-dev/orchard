# Combining weights and projections at the square

**Orchard · Research note N · 28 December 2026 (UTC+8)**<br>
This note improves the four-site bound of note F. A short certificate involves 36 local tuples and four weight products. A larger one is checked with integer arithmetic, including a covering of all the angles needed in the preflat argument. All values are in bits.

## 1. Bounds for a specified open example

At the vertices $a=(-1,0),a'=(1,0),b=(0,-1),b'=(0,1)$ in this order put

$$
          W'_2=\sum_{i,j=0}^1 |i,i,j,j\rangle
                                      +2|0,1,0,1\rangle+2|1,0,1,0\rangle.
$$

For this example in [E, Remark 7.14], the published two-point argument gives $2\sqrt2$ and modular flats give $4$. Write $F$ for the log value divided by $\ln 2$. Consider any rational tensor $U$ supported on the displayed positions with all four coefficients in the double diagonal nonzero.

**Theorem 1.** Every flat satisfies

$$
                          F(U)\ge 2.9058501455 .                                \tag{1}
$$

The same bound holds for every preflat provided the flattenings $ab|a'b'$ and $ab'|a'b$ of $U$ are both invertible. In particular it holds for $W'_2$. We do not know whether the exact value is always four.

We first give a weight test. In §3 a two-bit choice alone gives $F(U)>2.90425692034$ for flats. For the full flat conclusion a single symmetric calculation in §5 suffices. The preflat extension uses the decomposition and geometry of note F, §§7 and 9, and the remaining intervals. The two arguments are separated to make their different dependencies explicit.

## 2. A weighted collision test

Fix a block of $l$ bits. Give its words probability laws $p$ and $q$. Write $\mathcal R$ for the ordered quadruples $z=(x,x',y,y')$ of such words with $x-y=x'-y'$ over the integers, bit by bit. All diagonal quadruples are included. Assign two positive arrays $A$ and $B$ to pairs of words, normalized so that

$$
                \sum_{x,y}p_xq_y A_{xy}=\sum_{x,y}p_xq_y B_{xy}=1.
$$

For nonnegative real $u,v$, define

$$
 Z=\sum_{z\in\mathcal R}p_xp_{x'}q_yq_{y'}
       (A_{xy}A_{x'y'})^{-u}(B_{xy'}B_{x'y})^{-v}.                             \tag{2}
$$

All weights in products over several blocks will be multiplied. Let $r>0$ satisfy

$$
     r<2,\qquad
     lr/2<-\log\sum_x p_x^2,\qquad lr/2<-\log\sum_y q_y^2 .                      \tag{3}
$$

**Lemma 2.** In word length $k=lh$ one can select sets of $2^{kr/2+o(k)}$ distinct horizontal words and as many vertical words, each used at both of its opposite readers, with the following guarantees. Group all surviving off-diagonal entries by the empirical law of the $h$ quadruples of blocks. For each nonempty group let $S$ be the log count per bit and $p_1,p_2$ the average log counts per bit of distinct pairs in the two respective orientations. Thus $p_1$ uses $(x,y),(x',y')$ and $p_2$ uses $(x,y'),(x',y)$, now understood as full words. Then

$$
           S-r-2u(r-p_1)-2v(r-p_2)
                    \le r+l^{-1}\log Z+o(1) .                                   \tag{4}
$$

The error is uniform over the groups.

*Proof.* Independently sample lists of length $\lfloor 2^{kr/2}\rfloor$ from $p^{\otimes h}$ and $q^{\otimes h}$. By (3) the expected number of repeated pairs of positions within each list is negligible compared with its length. On the cross product of the lists the expected sum of the product weights $A$ is at most $2^{kr}$, and the same holds for $B$.

Sum the two negative-power factors of (2), multiplied together over all blocks, over collisions on **distinct** list positions on each side. Its expectation is at most $2^{2kr}Z^h$ by independence of the four sampled words. An off-diagonal entry always requires distinct words on each side. The local relation also holds on the two extra positions of $U$. Thus every off-diagonal term after deletion of duplicates is covered. By Markov's inequality we can simultaneously keep at least half the length of each list and bound all three nonnegative sums by $k$ times their respective bounds. Repetitions may be deleted without increasing any sum.

Within a group let $\alpha_1,\alpha_2$ be the log product weights per bit of its two $A$-pairs, and $\beta_1,\beta_2$ the analogous $B$ quantities. They are fixed by the empirical law. The two positive-weight estimates give

$$
     p_1\le r-(\alpha_1+\alpha_2)/2+o(1),\qquad
     p_2\le r-(\beta_1+\beta_2)/2+o(1).
$$

The negative-power estimate gives

$$
       S\le 2r+l^{-1}\log Z+u(\alpha_1+\alpha_2)+v(\beta_1+\beta_2)+o(1).
$$

Substitute the first two bounds into the last one. The error allowed here is $O((1+u+v)\log(k+1)/k)$ for fixed parameters. $\square$

## 3. A 36-tuple certificate for flats

**Lemma 3.** For a flat it suffices to have (3) and, for some $\eta>0$,

$$
 u=v=\eta,\quad
 r D_0< -l^{-1}\log Z,\quad
 D_0=\tfrac32+2\eta-\sqrt2\left(\sqrt{\eta(\eta+1/2)}+\tfrac14\right).              \tag{5}
$$

Then $F(U)\ge 2r$.

*Proof.* Use the two sets from Lemma 2. Write $T$ for the surviving full double diagonal. Note C, §2 gives $F(T)=2rk+o(k)$. The other entries are a polynomial number of groups for fixed $l$. If $F(U)<2r$, the sum law applied to the double diagonal as the whole restriction minus the other groups forces some group to have value at least $2rk-o(k)$ along a sequence of lengths. Take a subsequential limit of $S,p_1,p_2$ for those groups.

In note F, Lemma 8, take $t$ so $t/\sqrt{1+t^2}=1/(1+4\eta)$. We use only $t\le1$, as holds for the choices here. Put $R=\sqrt{2+2t^2}$, $a_0=2\sqrt2\,t$ and $b_0=2R-a_0$. The first derivative test (12) of note F forces both inequalities

$$
               (1+t+R)r\le a_0 S+b_0 p_i\qquad (i=1,2).
$$

Indeed otherwise a fixed sufficiently small displacement gives a strictly smaller value to linear order in $k$. Average, use $b_0/(4a_0)=\eta$, and substitute $D_0=(a_0+R-1-t)/a_0$. We obtain

$$
                0\le S-r-2\eta(r-p_1)-2\eta(r-p_2)+(D_0-1)r.
$$

This contradicts (4) and (5). To allow $t>1$ the same argument works for this fixed $t$ by taking a smaller displacement. All four costs in note F, Lemma 8 are unchanged as long as the four inner points are inside the outer square. $\square$

For $l=2$ use the order $00,01,10,11$ on both sides and set

$$
 \begin{gathered}
 p=(7,11,11,7)/36,\qquad q=(11,7,7,11)/36,\\
 H=\begin{pmatrix}
   7&4&4&2\\4&7&2&4\\4&2&7&4\\2&4&4&7
 \end{pmatrix},\qquad
        A_{xy}=\frac{36^2 H_{xy}}{5492},\qquad B_{xy}=A_{x,\bar y}.
 \end{gathered}
$$

The bar flips both bits. The two expectations are one. Take $\eta=1/7$, so $D_0=19/14-\sqrt2/4$. For $m=H_{xy}H_{x'y'}H_{x,\bar y'}H_{x',\bar y}$ the 36 tuples give the following sums of the integer masses $36^4p_xp_{x'}q_yq_{y'}$.

$$
 \begin{array}{c|rrrr}
                  m&196&256&784&2401\\ \hline
                  C_m&47432&68168&94864&23716
 \end{array}
$$

Consequently

$$
 Z=\frac1{36^4}\sum_m C_m
                     \left(\frac{5492^4}{36^8m}\right)^{1/7},
       \qquad 2.90425692034<-\frac{\log Z}{D_0}<2.90425692035 .                  \tag{6}
$$

Condition (3) holds in this range for $r$ half the displayed value. Letting $r$ increase to its threshold gives the claimed short bound. The program checks a lower certificate using upper seventh roots. The enclosure for $Z$ itself follows also by decrementing each of the four upward-rounded roots by one last unit.
## 4. One test for an interval of crossing angles

In this section assume both adjacent flattenings invertible. The angle here is a parameter of the preflat representation, even when the original vertices are placed on a Euclidean square. Write $a$ for a cosine rather than a vertex when used as a scalar, and put

$$
       c=\sqrt{(1+a)/2},\qquad b=\sqrt{(1-a)/2}.
$$

We can take $0\le a\le1$. Reversing the vertical axis interchanges the pairing conventions. In that case reverse the bits at both vertical readers as well, restoring the support relation. Indeed $(x,x',y,y')\mapsto(x,x',1-y',1-y)$ preserves $x-x'=y-y'$, sends the double diagonal onto itself and needs no assumption on the nonzero coefficients. Both flattening conditions are preserved.

Choose $u,v\ge0$, $0<g<1$ and define

$$
 D(a)=\tfrac32+u+v
     -c\left(\sqrt{u(u+g)}+\tfrac{1-g}{2}\right)
     -b\left(\sqrt{v(v+1-g)}+\tfrac g2\right).                                  \tag{7}
$$

For $a=0,u=v=\eta,g=1/2$ this is exactly $D_0$. For fixed parameters $D$ is convex as a function of $a$. In fact $D\ge1$ by the elementary unit-vector calculation below.

**Lemma 4.** Suppose finitely many closed intervals cover $[0,1]$. On each interval allow its own $l,p,q,A,B,u,v,g$, with (3) for one common $r$. Require $v=0$ on the interval ending at one. If at **both endpoints** of every interval

$$
                         rD(a)< -l^{-1}\log Z ,                                  \tag{8}
$$

then every preflat satisfies $F(U)\ge 2r$.

*Proof.* Use note F, Lemma 6 and §§7.3, 7.4, 9.1. It suffices in each component to prove $H(U)\ge(r/2)\tau$, where $\tau$ is the sum of the two diagonal lengths in that component. Their expected sum is four. The argument for collapsed axes in that note uses invertibility and gives the stronger $\tau$ when needed.

If a strict violation remains, use shifted crossings as in note F. The violation persists at all sufficiently late crossings. All four endpoint distances from their crossings stay bounded below. Pass to a subsequence with limiting cosine array $(a,-a;-a,a)$ as in note F, §9.1. Choose the parameters of an interval containing $a$. They stay fixed during all length limits. For each fixed shifted crossing use Lemma 2 and the component sum law. The full double diagonal after selection has value per bit tending to $(r/2)\tau_j$, using free copying to the crossing. Hence there is a sequence of off-diagonal groups whose limiting normalized value is at least that large. Take the length limit first and then the crossing limit for all log counts, passing to subsequences. Equation (4) holds in the limit.

We record two consequences. First $S\ge r$ by the short-segment test of note F, §§7.2 and 9.1. This argument uses only the number of nonzero entries in the selected group and the alphabet sizes. Second, each of the four individual projection counts has limiting log rate between $r/2$ and $S$. The upper bound is by projection. For the lower bound transmit each single letter from the crossing at cost at most its log alphabet size times that endpoint distance. All four single-letter rates are at most $r/2$. If any is strictly smaller, this star construction would cost strictly less than $(r/2)\tau_j$, since the four distances stay positive. Every adjacent projection has at least as many letters as either of its single-letter projections.

Here is the form of the midpoint argument needed for unequal projection counts. At a fixed shifted crossing use the four midpoints of note F, §9.2. The two pairs have radii proportional to $1$ and $t>0$, which can be chosen independently for each test. In that proof a pair projection of rate $p$ contributes $p$ times half the perimeter increment of its triangle. Therefore the coefficient of the inner diagonal is $S-p_1$, and each of the two sides incident to that projection has coefficient $p/2-r/4$. They are nonnegative in the limit by the previous paragraph. At each fixed crossing they are nonnegative after the length limit, by the same single-letter argument. All coefficients of the outer distances are $r/4$. The upper estimates by the squared midpoint inequality in note F apply with those coefficients. The four inner sides have the same limiting bound $\sqrt{c^2+t^2 b^2}$, so only the average $p_1$ remains. The first inequality of (21) there becomes

$$
     r(c^2+t b^2)\le 2tb(S-p_1)
                       +\sqrt{c^2+t^2b^2}(2p_1-r).                              \tag{9}
$$

The same proof works for every $t>0$ since the displacement is taken to zero first. Interchange $c,b$ and replace $p_1$ by $p_2$ for the other orientation. This reuses the same offending groups, because (9) bounds a fixed group from above. The geometric estimates do not require simultaneous optimization over groups.

For $b,c>0$ divide (9) by the square root. The pair $(c,tb)$ normalized to unit length ranges over the positive quarter circle. Taking the closure gives, for every nonnegative unit vector $(x,y)$,

$$
  0\le 2y(S-r)-2(1-y)(r-p_1)+r(1-cx-by).                                      \tag{10}
$$

The other orientation satisfies the same inequality with $c,b$ and $p_1,p_2$ exchanged. If $b=0$, (9) implies $p_1\ge r$, so (10) still holds because $S\ge r$. For the other orientation in this case (9) alone with $b,c$ exchanged only gives $S\ge r$. The stronger one-axis projection bound for that other orientation does not follow by normalization. We handle this endpoint separately below.

For the first orientation multiply (10) by $w_1=u+g/2$ and use the unit vector defined by

$$
                w_1(x,y)=(\sqrt{u(u+g)},g/2).
$$

For the other take $w_2=v+(1-g)/2$ and the vector with $w_2(x',y')=(\sqrt{v(v+1-g)},(1-g)/2)$. Add the inequalities. The result is

$$
        0\le S-r-2u(r-p_1)-2v(r-p_2)+(D(a)-1)r .
$$

Here $D(a)-1$ is a sum of nonnegative dot-product deficits weighted by $w_1,w_2$. If $b=0$ use parameters with $v=0$ on the interval ending at one. The second vector is then $(0,1)$ and the only second inequality needed is $S\ge r$. Combining with (4) gives $0\le rD(a)+l^{-1}\log Z$. Convexity and the two endpoint tests (8) give a contradiction on the whole interval. This proves the lemma. $\square$
## 5. The ten-bit witness

The finite data are in check/orbits.json. Only integer entries of this file are needed. The probabilities and tilt arrays are specified up to normalization. Here are the conventions to make the table reproducible.

Index the bits by $0,\ldots,9$, bit 0 least significant. A transformation $(\pi,m)$ puts input bit $\pi_i$ at output position $i$ and then takes the bitwise exclusive-or with $m$. Generate a permutation group with the five rows

$$
 \begin{array}{c|r}
 \pi_0,\ldots,\pi_9&m\\ \hline
 1,2,9,5,4,6,8,7,3,0&216\\
 0,1,2,3,4,5,6,7,8,9&1023\\
 0,3,6,1,4,7,2,5,8,9&0\\
 1,2,0,4,5,3,7,8,6,9&0\\
 0,2,1,3,5,4,6,8,7,9&0
 \end{array}
$$

The ten word orbits have least elements

$$
       0,1,3,7,10,14,78,84,118,238.
$$

In this order, use the two ten-entry probability arrays in the file as **per-word** masses for the corresponding orbits. Normalize by summing over all 1024 words, including their orbit multiplicities. The sums of squared probabilities are both less than $1/256$, which implies (3) at the rates used here.

On pairs act by the same transformation on both words. In order of least $1024x+y$ the 1248 orbits carry positive integer scores from the array named tilt. Divide by the expectation under $p_xq_y$ to form $A$. Set $B_{xy}=A_{x,\bar y}$. The second generator makes both probability laws invariant under complementation, so this array also has expectation one.

For the orthogonal flat calculation use

$$
              \eta=2287651/2^{24},\qquad l=10.
$$

The resulting upward-rounded $Z^+$ in (2) satisfies

$$
               2.9058501464<
                   \frac{-2\log Z^+}{10D_0}<2.9058501465.                       \tag{11}
$$

Lemma 3 proves the flat bound. It requires no averaging over components and gives the slightly stronger lower bound $2.9058501464$.

For completeness the sum is computed as follows. For each $x$, choose disjoint bit masks $d,g'$. The quadruple has $x'=x\oplus d$, $y=x\oplus g'$ and $y'=x\oplus d\oplus g'$, where $\oplus$ here denotes bitwise exclusive-or. This is a bijection because where $x$ flips to $x'$ one must have $x=y$ and $x'=y'$. It includes $d=0$. There are $6^{10}=60466176$ ordered quadruples in total. The group preserves the relation by permuting coordinates and flipping all four bits at any switched coordinate. It also preserves both weight arrays, since complementation commutes with the generators. It suffices to sum $3^{10}$ contributions per representative of $x$ with the corresponding multiplicity. Sorting the two pair-orbit indices within each orientation gives 26102 distinct four-index classes. This compression groups equal contributions. It does not discard repeated terms or impose an independence assumption on them.

## 6. All remaining angles and integer checks

Use $2r=2.9058501455$. The arrays named symmetric and one-bit (the latter with an underscore in the file) respectively use ten-bit and one-bit laws. Each row begins with the right endpoint of a closed interval in units of $10^{-10}$. The first left endpoint is zero and every subsequent one equals the preceding right endpoint. The next fields in each row are $u,v,g$ in units of $2^{-24}$. The first 24 intervals, up to $a=0.26$, use the ten-bit arrays of §5. In the last six rows take $l=1$, $p=q=(1/2,1/2)$. Their final two entries give $\alpha,\beta$ in units of $2^{-24}$. Set $A$ equal to $1+\alpha$ on equal bits and $1-\alpha$ on unequal bits. For $B$ use $1+\beta$ on unequal bits and $1-\beta$ on equal bits. Then (2) is

$$
 \frac{(1+\alpha)^{-2u}(1-\beta)^{-2v}
       +(1-\alpha)^{-2u}(1+\beta)^{-2v}
       +(1+\alpha)^{-2u}(1+\beta)^{-2v}}8 .
$$

The last interval has $v=0$ as required. The verifier checks the ordering and coverage of the closed intervals and gives the following strict lower certificates for $-2\log Z^+/(lD(a))$ at both endpoints of every interval.

$$
  \begin{array}{c|c|c}
      \text{range}&\text{intervals}&\text{lower bound}\\ \hline
      {[0,0.26]}&24&2.905850145545\\
      {[0.26,1]}&6&2.906159806394
  \end{array}
$$

This proves (8). The **preflat** conclusion of Theorem 1 follows from Lemma 4. The endpoint argument checks a continuum of angles by convexity, independently of how the parameters were searched for.

The finite checks in weighted.py use $2^{72}$ as a fixed denominator. For a positive rational number $x$ first round $1/x$ up to that grid, then repeatedly take an integer square root with upward rounding. Use the binary digits of $u,v$ to multiply the needed factors for $x^{-u},x^{-v}$, rounding up after each multiplication. Every contribution is nonnegative. The finite sum with the exact probability masses therefore bounds $Z$ from above. For (6) use integer bisection of seventh powers. Logarithms are enclosed by the positive series and tail in bounds.py after binary scaling to $[1,2]$. The square roots in (7) use two-sided enclosures. These operations use no fitted decimal error tolerances.

## References and verification boundary

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=46), Problem 7.13 and Remark 7.14. The statement is a lower bound for the explicit example. It does not give the value four for all perturbations.
- [A] OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L609-L790), on spectral spaces, movement and copying.
- The geometric inputs used in the two proofs are in notes C and F. The copying argument, the representation of preflats, the limiting geometry and the probabilistic selection of arbitrarily long lists are mathematical arguments. The program checks (6), (11), the finite data and the scalar inequalities of Lemma 4. Tilt.lean checks the scalar implications of (4), (9) and the strict endpoint bounds, including interpolation and the collapsed angle. The earlier Projections.lean concerns note F.
