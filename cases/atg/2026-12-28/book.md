# A price bound for the three-page book

**Orchard · Research note S · 28 December 2026 (UTC+8)**<br>
We answer Question 10.1 of Tomar [T, v9] affirmatively for every spectral price system on the book, over any field. The bound has a uniform additive margin. The proof uses just two boundary values of a deletion difference from Yan and Gan [YG, §8]. The same argument gives a lower bound at arbitrary heights and offsets. It proves the four-site inequality of Singh [S] when the three feet coincide.

## 1. Statement

Let $\Pi$ consist of three copies of $[0,\infty)$ identified at $0$, with the path metric. Write $e_i$ for the three unit directions. On $\mathbb R\times\Pi$ use the Euclidean product metric. Its spine is the line $\mathbb R\times\{0\}$. We take the binary shared-label price $\delta$ of a finite list, in the given metric scale. The price of two sites is their distance. For a list of four sites let $B$ be the sum over its four triples of the minimum, over centers, of the sum of the three distances to the center.

**Theorem 1.** Put $P_i=(0,e_i)$ and $Q=(L,0)$. For all $L\ge0$,

$$
 \begin{aligned}
 \delta(P_1,P_2,P_3,Q)&\ge \frac43+C(L),\\
 C(x)&=\frac32\sqrt{1+x^2}-\frac12\sqrt{x^2+1/9},\\
 \frac43+C(L)&>\frac34(1+\sqrt3+L)+\frac{2}{25}.
 \end{aligned}                                                   \tag{1}
$$

For $L>1/\sqrt3$ the term before the margin on the last line is $B/4$, exactly the target in [T]. Indeed, pair distances $2$ give a lower bound of $3$ for the triple off the spine, attained at its common foot. The other triples lie in planes. The center at spine coordinate $1/\sqrt3$ has angles $120^\circ$ and cost $L+\sqrt3$. Each such plane is convex and projection to it cannot raise the cost. At $L=\sqrt3$ the new lower bound is $(13-\sqrt7)/3$, about $3.4514$, compared with the required $3(1+2\sqrt3)/4$, about $3.3481$. The first expression is a lower bound, not a determination of the price.

## 2. Two ends and one inequality on thresholds

Here are the inputs we take from [YG]. They apply to field spectral spaces by restriction to positive integer arrays [YG, §2 and Appendix A]. In particular the data include compatible prices of tensors, beyond just a submodular function on point sets. The three-group extremum and the computer certificates of [YG] are not needed.

We may take prices homogeneous about the spine origin $c$. In fact use the tangent prices there [YG, Lemma 5.1]. The tangent cone is the same book. For a tensor with sites $X$ the new price is the limit of its price at $aX$ divided by $a$ as $a$ decreases to zero. Convexity and the zero value at coincidence make this quotient nondecreasing in $a$. Thus the original shared price dominates the new one, while distances are unchanged. Restrict to the convex book in the ambient tangent construction. We write $\delta_0$ for its shared price.

Fix an orientation of the spine and abbreviate $(t,0)$ to $t$ when it occurs in a list. For a finite nonempty list $S$ set

$$
 R(S)=\lim_{T\to\infty}\{\delta_0(S,-T)-T\}.
$$

Write $R_+$ and $R_-$ for the two orientations, using the corresponding coordinates in each. By [YG, Lemma 8.1],

$$
 \delta_0(S)=R_+(S)+R_-(S).
$$

Each $R$ is monotone on lists, convex along geodesics moved simultaneously, and takes the value $t$ on the singleton $t$. In particular $E(t)=R(S,t)$ is continuous and $E(t)\ge t$. No identification of the two functions by a symmetry is used.

If $S$ consists of $(x_i,a_i e_i)$ with $a_i>0$, [YG, (8.1)] gives the right derivative of $E$ as $P((t-x_i)/a_i:i\in S)$. We write $P_{12}$ or $P_{123}$ to specify the list. We need the following two facts.

- Adding a constraint decreases $P$ weakly. Two distinct rays make opposite directions on a line. By [YG, (8.3)], for $u+v\ge0$ the value $P_{12}(u,v)$ is $p(u)+p(v)-1$, where $p(u)=(1+u/\sqrt{1+u^2})/2$. Indeed the interval is $[-v,u]$ for the scalar variable of that formula. For $u+v<0$ the value is zero. The other pairs have the same law.
- By [YG, Lemma 8.2 with upper threshold $+\infty$], the nonnegative difference

$$
 D(u,v,w)=P_{12}(u,v)-P_{123}(u,v,w)
$$

has convex inverse square root on segments with positive endpoint differences. Thus its value anywhere on a segment is at least the smaller endpoint value. If either endpoint value vanishes, the last assertion follows from nonnegativity.

**Lemma 2.** If $u+v,u+w,v+w\ge0$, then

$$
 P_{123}(u,v,w)\le p(u)+p(v)+p(w)-1-p(u+v+w).                     \tag{2}
$$

**Proof.** Put $s=u+v+w$. At $(-w,s,w)$ the first and third constraints leave an interval of length zero, so the triple value vanishes. The deletion difference is $p(s)-p(w)$ since $p(-w)=1-p(w)$ and $s-w\ge0$. The point $(s,-w,w)$ has the same difference by the second and third constraints. Our point lies on their segment since $-w\le u\le s$ and $u+v=s-w$. This includes the degenerate segment. Apply the second fact and subtract from $P_{12}$. $\square$

## 3. Proof of Theorem 1

For the three unit sites set $u=v=w=t\ge0$. The segment in Lemma 2 uses exactly $(-t,3t,t)$ and $(3t,-t,t)$. Its midpoint gives

$$
 E'_+(t)\le 3p(t)-1-p(3t)=C'(t).
$$

The right-derivative comparison on $[x,b]$, $0\le x<b$, yields $E(x)-C(x)\ge E(b)-C(b)$. Alternatively, integrate the inequality almost everywhere, since finite convex functions on the real line are locally absolutely continuous. Now $E(b)\ge b$ and $C(b)-b\to0$. Thus $E(x)\ge C(x)$.

The common foot $c$ is on the segment between any two $P_i$, so inserting it is free for the shared price by convexity and repetition of sites. In the positive end keep $Q$, and in the negative end keep $c$. By monotonicity, with $S=(P_1,P_2,P_3)$,

$$
 \delta(S,Q)\ge\delta_0(S,Q,c)\ge R_+(S,Q)+R_-(S,c)
                    \ge C(L)+C(0).
$$

In particular $C(0)=4/3$. This step allows the two ends of the same book to have different prices.

For the margin put $r=\sqrt{1+L^2}$. Rationalizing the difference gives $C(L)-r\ge2/(9r)$. By the arithmetic-geometric mean inequality

$$
 \frac{r}{16}+\frac{2}{9r}\ \ge\ \frac{1}{3\sqrt2}\ >\ \frac{47}{200}.
$$

Cauchy gives $15r\ge12L+9$, and $\sqrt3\le26/15$. Consequently the gap in (1) before the margin is greater than

$$
 \frac43+\frac{9}{16}+\frac{47}{200}-\frac34(1+26/15)
 = \frac{97}{1200}>\frac{2}{25}.
$$

This proves Theorem 1. $\square$

## 4. Different heights and different feet

Write $P_i=(x_i,a_i e_i)$ with $a_i>0$, $Q=(q,0)$ and define

$$
 \begin{aligned}
 b&=\left(\sum_i 1/a_i\right)^{-1}, & y&=b\sum_i x_i/a_i,\\
 h_{ij}&=\frac{a_j x_i+a_i x_j}{a_i+a_j}, &
 S(t)&=\sum_i\sqrt{(t-x_i)^2+a_i^2},\\
 C_*(t)&=\tfrac12\left(S(t)-\sqrt{(t-y)^2+b^2}\right).
 \end{aligned}
$$

Let $\ell,h$ be the minimum and maximum of the four numbers $q,h_{12},h_{13},h_{23}$.

**Theorem 3.** The shared price satisfies

$$
 \delta(P_1,P_2,P_3,Q)\ge C_*(\ell)+C_*(h).                        \tag{3}
$$

**Proof.** Each $h_{ij}$ is the intersection of the geodesic $P_iP_j$ with the spine. Hence we may insert both endpoints. For $t\ge h$, the three thresholds $(t-x_i)/a_i$ have nonnegative pair sums. Their sum is $(t-y)/b$. Lemma 2 therefore bounds the positive end derivative by $C_*'(t)$. Here the asymptote has an intercept,

$$
 C_*(t)=t-\tfrac12(\sum_i x_i-y)+o(1)\qquad (t\to+\infty).
$$

The comparison from Section 3 gives $R_+(P_1,P_2,P_3,h)\ge C_*(h)+(\sum_i x_i-y)/2$. Under reversal all horizontal coordinates change sign. The negative end, tested at $-\ell$ in its own coordinates, gives $C_*(\ell)-(\sum_i x_i-y)/2$. Adding cancels the intercepts. $\square$

**Corollary 4.** When the three feet coincide, the four-site inequality $B<4\delta$ holds for all positive heights and every spine coordinate.

**Proof.** Translate the common foot to zero and reverse coordinates if needed so that $Q=L\ge0$. Use units in which $b=1$. This is a change of units in (3) and in the distances. Write $A=\sum_i a_i$. Then $A\ge9$ by Cauchy. For $0\le t\le L$ use center $0$ for the triple of page sites and center $t$ for each other face. We have

$$
 \begin{aligned}
 B&\le A+2S(t)+3(L-t),\\
 4\delta&\ge2(A-1+S(L)-\sqrt{1+L^2}),\\
 S(t)&\le A+t^2/2,\qquad S(L)\ge\sqrt{A^2+9L^2}.
 \end{aligned}
$$

The last line uses $\sum 1/a_i=1$ for the upper estimate and the triangle inequality for the vectors $(a_i,L)$ for the lower one. It is sufficient that

$$
 A+2+2\sqrt{1+L^2}+t^2-3t+3L < 2\sqrt{A^2+9L^2}.
$$

For $L\le3/2$ take $t=L$. The left side is at most $A+2+\sqrt{13}+9/4<2A$. For $L\ge3/2$ take $t=3/2$. The left side is at most $A+5L+5/12$ since $\sqrt{1+L^2}\le L+1/(2L)$. By Cauchy the right side is at least $(\sqrt{11}/3)A+5L$, strictly larger for $A\ge9$. $\square$

This covers all centered configurations of this form. Equation (3) is only a price estimate for general offsets. We have not derived the general four-party conjecture from it.

## 5. Scope of the checks

The Lean module Book states the two end hypotheses separately. Its EndPrice structure takes the needed consequences of [YG] as inputs. From them it checks the midpoint argument, the right-derivative comparison with a finite cutoff, both ends and the uniform margin in Theorem 1. It does not formalize the spectral or tangent-cone theory. The more general arguments of Section 4 are given here in ordinary mathematics.

## References

- [T] T. S. Tomar, [Euclidean prices for tensors and graphs, v9, Question 10.1](https://hexagonmath.org/pdf/2612.00226v9#page=79).
- [YG] R. Yan and T. Gan, [A three-group formula for the universal asymptotic rank exponent of tensors, v1](https://hexagonmath.org/pdf/2612.05934v1), in particular [Lemmas 8.1 and 8.2](https://hexagonmath.org/pdf/2612.05934v1#page=28).
- [S] D. P. Singh, [Can four hard tensors stay hard together?, v1, Conjecture 1 and Proposition 3](https://hexagonmath.org/pdf/2612.07882v1#page=1).
