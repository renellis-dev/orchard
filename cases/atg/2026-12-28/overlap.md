# Overlapping tensors in even order

**Orchard · Research note T · 28 December 2026 (UTC+8)**<br>
For every even order at least eighteen, the sharp exponent for the product of one arbitrary tensor on each codimension-one face is $2m(m-1)$, where the number of parties is $2m$. This proves an infinite part of Singh's Conjecture 1 [S]. The proof selects two centers on a diameter by sorting the sites once. The two central entries pay for one another when all the deletion costs are added. The argument is analytic and uses no numerical search.

## 1. The claim and the spectral reduction

**Theorem 1.** Let $m\ge9$ be an integer and let $D\ge2$. Over any field, for each $i=1,\ldots,2m$ take an arbitrary tensor $T_{-i}$ on all parties except $i$, with local dimensions at most $D$. Give it a trivial leg at $i$. With tensor products grouping corresponding parties and without contraction,

$$
 \widetilde R\left(\mathop{\boxtimes}_{i=1}^{2m} T_{-i}\right)\le D^{2m(m-1)}.       \tag{1}
$$

For integral $D$ equality is attainable for every such $m,D$.

For equality, split the parties into two groups of $m$. In every face match $m-1$ disjoint pairs across the split, use dimension-$D$ identity matrices on these pairs and a fixed nonzero vector on the remaining party. The common flattening gives the required lower bound, also in every power. This sharpness construction is [S, Proposition 2].

Here are the spectral inputs to the upper bound. By [Z, Theorems 2.15 and 3.15] a normalized spectral point gives $2m$ sites $X=(x_1,\ldots,x_{2m})$ in a complete geodesic CAT(0) spectral space, with shared binary-label price $\delta(X)=1$. Repeated sites are allowed. In arbitrary units write $\Delta=\delta(X)$ and set

$$
 F_i=\inf_z\sum_{j\ne i}d(x_j,z),\qquad B=\sum_i F_i.
$$

We will prove

$$
                       B\le 2m(m-1)\Delta.                           \tag{2}
$$

At unit price the value of $\log_2\varphi(T_{-i})$ for a nonzero factor is at most $F_i\log_2D$. Indeed place its coefficients at $z$ and route each active leg to its site with a wire. Summing at the same $\varphi$ and taking the maximum proves (1). A zero factor is immediate. This is the upper-bound direction of [S, Proposition 3]. We need no attainment of face capacities.

Use the quadratic wire inequality [Z, Lemma 3.2] for arbitrary nonnegative weights,

$$
        \sum_{i<j} b_i b_j d(x_i,x_j)
              \le\frac{\Delta}{4}\left(\sum_i b_i\right)^2.            \tag{3}
$$

Let $A,B_0$ be sites realizing the diameter $d$ of $X$. Thus $d\le\Delta$. Write $\gamma(h)$ for the point at distance $h$ from $A$ on their segment. For a site $x$ put

$$
 p=d(x,A),\quad q=d(x,B_0),\quad f(h)=d(x,\gamma(h)).
$$

The letter $d$ denotes both the metric and the diameter when used alone. In particular $p,q\le d$. The zero diameter case of (2) is immediate.

## 2. A pointwise estimate on a diameter

**Lemma 2.** For each $h\in[0,d]$ there are numbers $p',q'$ with

$$
 \begin{gathered}
 0\le p'\le p,\qquad 0\le q'\le q,\qquad p'+q'\le 2\Delta-d,\\
 f(h)^2=(1-h/d)(p')^2+(h/d)(q')^2-h(d-h).
 \end{gathered}                                                     \tag{4}
$$

The numbers can depend on $h$ and on $x$.

**Proof.** This is the diameter-segment version of the tangent half-plane argument of [AMV, Lemmas 5.2 and 7.2, and the proof following Lemma 7.2]. Take an interior point where the convex function $f$ is differentiable and $f>0$. In the metric tangent cone based there, the vectors towards the two endpoints are opposite with lengths $h,d-h$. The vector towards $x$ has length $f(h)$. By first variation the cosines of its angles with the two endpoint directions are opposite numbers. The angles therefore sum to $\pi$. If both are positive, the two shortest arcs through the direction to $x$ concatenate to an interval of length $\pi$ in the space of directions. It is isometric since its endpoints have distance $\pi$. Its cone is a Euclidean half-plane. If an angle is zero, use the boundary line.

Let $p',q'$ be the two distances from the third vector to the two endpoint vectors. The logarithm map to the tangent cone contracts distances. It also does not increase the shared price, by simultaneous convexity and contraction to the basepoint [AMV, Lemma 5.2], or [YG, Lemma 5.1]. The tangent triangle has price at least its Euclidean semiperimeter by [AMV, Lemma 7.2]. For collinear sites this follows from the extreme pair. Hence $d+p'+q'\le 2\Delta$. The last line of (4) is the Euclidean squared-distance identity. At $f(h)=0$ take $p'=h,q'=d-h$. For all remaining parameters, including endpoints, pass to a converging subsequence of the bounded pairs along differentiability points. $\square$

If $\Delta=d$, (3) with weights $1,1,2v$ on the endpoints and any site gives $p+q\le d$ by letting $v\downarrow0$. Thus all sites are on the diameter segment. After deleting one site, pairing the $m-1$ left sites with the $m-1$ right sites around the remaining median gives $F_i\le(m-1)d$. This proves (2) in that case.

For the rest of the proof measure lengths and prices in units of $\Delta-d$, so

$$
                          \Delta=d+1.                               \tag{5}
$$

In particular $p'+q'\le d+2$. For $d\ge2$ define

$$
           \phi(t)=\sqrt{t^2+4(1-t/d)},\qquad g(t)=\phi(t)-t.
$$

Taking the maximum of the weighted sum of squares in (4) over $p',q'\le d$ with $p'+q'\le d+2$ gives

$$
               f(h)\le\max\{\phi(h),\phi(d-h)\}.                     \tag{6}
$$

Indeed we can first increase the two numbers to their sum constraint. Convexity on the resulting segment reduces to $(2,d)$ and $(d,2)$.

## 3. Short diameters

The CAT(0) variance inequality at the barycenter $z$ of the uniform list, followed by Cauchy and (3), gives

$$
 \left(\sum_i d(x_i,z)\right)^2
   \le 2m\sum_i d(x_i,z)^2
   \le \sum_{i<j}d(x_i,x_j)^2 \le m^2 d(d+1).
$$

For the middle bound, average the variance inequality over all sites as test points. This is the estimate used by [L, proof of Theorem 4.1]. Use the same $z$ after each deletion. If $d\le7$, then $d/(d+1)\le7/8<(16/17)^2\le ((2m-2)/(2m-1))^2$, which proves (2).

For $7\le d\le8$ use $\gamma(d/2)$ after each deletion. The two endpoints contribute $d$ together, while the other $2m-2$ distances are at most $\sqrt{d^2+8}/2$ by (6). This gives

$$
 B\le (2m-1)\left[d+(m-1)\sqrt{d^2+8}\right].
$$

On this interval $\sqrt{d^2+8}\le 1+15d/16$. After squaring this is $31d^2-480d+1792\le0$, which follows from convexity and the values at 7 and 8. Therefore

$$
 \frac{d}{m-1}+\left(2-\frac1m\right)(\sqrt{d^2+8}-d)
 \le \frac d8 + 2(1-d/16)=2.
$$

After rearrangement this is sufficient for (2).

## 4. Assigning each site a position on the segment

From now on $d\ge8$. Fix

$$
 \lambda=\frac{15}{4},\qquad \alpha=\frac8{17},
 \qquad K=\frac{169}{68}=\frac{17}{4}-\alpha\lambda .
$$

The particular constants keep the final comparison valid down to $m=9$.

**Lemma 3.** To each site $x$ we can assign a number $v$ in $[\lambda,d-\lambda]$ with the following three properties.

$$
 \begin{aligned}
  f(h)&\le h+g(h)                       &&(v\le h\le d),\\
  f(h)&\le d-h+g(d-h)                   &&(0\le h\le v),\\
  f(v)&\le\alpha\min(v,d-v)+K .
 \end{aligned}                                                      \tag{7}
$$

We can assign $A$ to $\lambda$ and $B_0$ to $d-\lambda$. In addition, writing $r=\min(v,d-v)$, we may require

$$
                    r\le17/4\quad\Longrightarrow\quad f(v)\le40/9.   \tag{8a}
$$

**Proof.** Use the coordinates

$$
       s=\tfrac12(p-q+d),\qquad u=\tfrac12(p+q-d).
$$

Then $p=s+u$, $q=d-s+u$ and $0\le u\le\min(s,d-s)$. The sharpened three-mass estimate of [L, proof of Lemma 4.2] is

$$
                       u^2\le u+s(1-s/d).                            \tag{8}
$$

Here is a direct choice of weights. For $u\le1$ this is immediate. Otherwise put the nonnegative masses $d(u-1)+s$, $du-s$, $d$ on $A,B_0,x$ respectively. Their sum is $2du$. Subtracting the right side of (3) from the left gives

$$
                 d\big[du^2-du-s(d-s)\big]\le0,
$$

as claimed.

Orient the segment so that $s\le d/2$. In this orientation take

$$
              v=\max\{\lambda,(s+1)d/(d+2)\},\qquad
              c=(1+2/d)v-1.
$$

We have $\lambda\le v\le d/2$ and $c\ge\max(1,s)$. Apply (4) at $v$. We can dominate $p',q'$ by $y+1,d-y+1$ respectively for some $y\in[1,d-1]$ as follows.

- If $u\le1$, take $y=\max(1,s)$. This uses $q'\le d$ when $s<1$.
- If $u>1$, put $w=u-1$ and take $y$ in $[s-w,s+w]\cap[p'-1,d+1-q']$. This intersection is nonempty by $p'\le p$, $q'\le q$, $p'+q'\le d+2$. The first interval is contained in $[1,d-1]$ because $u\le\min(s,d-s)$.

In both cases $1\le y\le 2c-1$. Completing the square in (4) gives

$$
 \begin{aligned}
 f(v)^2
 &\le (1-v/d)(y+1)^2+(v/d)(d-y+1)^2-v(d-v)\\
 &=(y-c)^2+4(1+1/d)v(1-v/d)\\
 &\le (1-c)^2+4(1+1/d)v(1-v/d)=\phi(v)^2.
 \end{aligned}                                                      \tag{9}
$$

Also $\phi(v)\le\phi(d-v)$ since $v\le d/2$ and $d\ge8$. The function $h\mapsto f(h)^2-h^2$ is convex by CAT(0). Compare it on $[v,d]$ with the affine function $4(1-h/d)$, using (9) at $v$ and $q\le d$ at $d$. This proves the first line of (7). The other direction follows by reversing the segment and using $p\le d$. Undoing the initial choice of orientation just interchanges the two bounds.

If $v=\lambda$, (9) gives $f(v)\le\sqrt{\lambda^2+4}=17/4$. Otherwise $s=c$. Set $w=\max(0,u-1)$. Now $|y-c|\le w$ since $s=c\ge1$. If $w\le1$, (9) gives $f(v)^2\le 1+4v\le5v-2$. If $w>1$, (8) gives $w^2\le s(1-s/d)-w\le s-1$. Therefore

$$
 f(v)^2\le s-1+4(1+1/d)v(1-v/d)
 \le 5v-2+(6v-4v^2)/d\le5v-2.
$$

Finally

$$
 \sqrt{5v-2}\le\alpha v+\frac{5}{4\alpha}-\frac{2\alpha}{5}
                  <\alpha v+K
$$

by completing a square and substituting $\alpha=8/17$. This proves the last bound. For (8a) use either $17/4$ or $\sqrt{5(17/4)-2}=\sqrt{77}/2$, both less than $40/9$. The assignment rule gives the claimed values on the endpoints. $\square$

**Lemma 4.** Throughout $[\lambda,d-\lambda]$ we have

$$
                         g(h)+g(d-h)\le\frac12.                      \tag{10}
$$

**Proof.** The function $\phi$ is the Euclidean norm of $(h-2/d,2\sqrt{1-1/d^2})$, hence convex. The maximum of the symmetric convex sum is at an endpoint. At $\lambda$ the square-root tangent estimates give

$$
 \begin{aligned}
  g(\lambda)&\le\tfrac12-\frac{2\lambda}{d(17/4)},\\
  g(d-\lambda)&\le\frac{2\lambda}{d(d-\lambda)}
                \le\frac{2\lambda}{d(17/4)}.
 \end{aligned}
$$

Writing $G(h)=g(h)+g(d-h)$, we will also use the refinement

$$
                 \min(h,d-h)\ge17/4\quad\Longrightarrow\quad
                 G(h)\le 8/17.                                    \tag{10a}
$$

Indeed $g(h)\le (2/h)(1-h/d)\le(8/17)(1-h/d)$ by rationalization. Add the reflected inequality. $\square$

## 5. One ordering for all deletions

Order the sites by their assigned positions $v_1\le\cdots\le v_{2m}$. In ties choose the diametral sites $A$ first and $B_0$ last. Write $a=v_m$, $b=v_{m+1}$. For each deletion from the right half use center $\gamma(a)$, and for each deletion from the left half use $\gamma(b)$. These are admissible centers, with no claim of optimality. The total contribution of a left site $i\le m$ to this upper bound is

$$
                          m f_i(a)+(m-1) f_i(b).
$$

For a right site the multiplicities are reversed. First consider the $m-1$ entries strictly before index $m$ and the $m-1$ strictly after index $m+1$. Bound the left distances by $h+g(h)$ and the right ones by $d-h+g(d-h)$. At the two endpoints the errors vanish. The subtotal is at most

$$
 \begin{aligned}
 &(m-1)\{ma+(m-1)b +m(d-b)+(m-1)(d-a)\}\\
 &\quad +(m-2)\{m g(a)+(m-1)g(d-a)+(m-1)g(b)+m g(d-b)\}.
 \end{aligned}                                                      \tag{11}
$$

The error braces have coefficients $m$ on $g(a),g(d-b)$ and $m-1$ on the other two. We will use their upper bound $m$ from (10) and nonnegativity when $m\ge10$.

For the middle left site use $f_m(b)\le f_m(a)+b-a$ and (7). Since $\alpha\le(m-1)/(2m-1)$, its contribution is at most

$$
 (2m-1) f_m(a)+(m-1)(b-a)\le (m-1)b+(2m-1)K.
$$

The middle right site contributes at most $(m-1)(d-a)+(2m-1)K$ by reversal. The two terms involving $b$ and $d-a$ complete the main terms of (11) to $2m(m-1)d$.

For $m\ge10$ this gives

$$
 B\le 2m(m-1)d+m(m-2)+2(2m-1)K\le 2m(m-1)(d+1).
$$

The last step is $2(2m-1)K\le m^2$, which holds since $4K<10$.

## 6. The boundary order eighteen

At $m=9$ retain the exact multiplicities in (11). Put

$$
 \begin{aligned}
 U&=9f_m(a)+8(f_m(b)-b),\\
 V&=9f_{m+1}(b)+8(f_{m+1}(a)-(d-a)).
 \end{aligned}
$$

As in Section 5, both are at most $17K=169/4$. The full upper bound can be written

$$
 B\le144d+
 \{U+63G(a)-7g(b)\}+\{V+63G(b)-7g(d-a)\}.                           \tag{12}
$$

For example, $g(b)$ has coefficient $63-7=56$ and $g(d-b)$ has coefficient $63$. This distinction matters at this order.

Each brace is at most $72$. For the first put $r=\min(a,d-a)$. If $r\ge17/4$, (10a) gives

$$
 U+63G(a)-7g(b)\le169/4+504/17<72.
$$

If $r\le17/4$, use (8a) and the first line of (7) for site $m$ at $b$. This gives

$$
 U+63G(a)-7g(b)
 \le 9(40/9)+g(b)+63/2\le 72.
$$

For the second brace reverse the segment and interchange the middle sites. Thus (2) holds for $m=9$ as well. This proves Theorem 1. $\square$

## 7. What is used

The split, the comparison with a marginal position on the diameter and the two-center estimate do not require planar sites or a tree hull. They use only the CAT(0) inequality, (3), and the individual triangle comparisons (4). No single Euclidean model is assumed for different $h$ or different sites. In particular (4) is stronger than ordinary CAT(0) triangle comparison because of its bound on $p'+q'$. Replacing it by an unproved semiperimeter bound for the original three sites would invalidate the argument in a branching space.

This proof gives a sufficient threshold. It does not say that the threshold is necessary. In particular it leaves the four-party case open in general. Note S treats a separate family of four sites.

The six Lean modules FaceSum, FaceAxis, FaceSite, FacePath, FaceOrder and FaceScale check the normalized implication for $\Delta>d$. The terminal theorem is Orchard.Faces.overlapping in FaceScale. Its Diameter hypothesis lists the geometry explicitly. It includes the three-label wire inequality, the tangent comparison (4), the two CAT chord inequalities, a barycenter estimate, distance and endpoint properties, and legitimate test-center costs. The verification includes the selection of the two middle labels, ties, and all deletion multiplicities. The spectral inputs, the case $\Delta=d$, and the transfer to asymptotic rank remain paper arguments.

## References

- [S] D. P. Singh, [Can four hard tensors stay hard together?, v1](https://hexagonmath.org/pdf/2612.07882v1), Conjecture 1, Propositions 2 and 3.
- [Z] H. Zhou, [Asymptotic Spectral Geometry and the Complexity of Tensors, v3](https://arxiv.org/pdf/2611.38525v3), Theorems 2.15 and 3.15, Lemma 3.2.
- [L] Y. Liu, [A uniform exponent bound for asymptotic tensor rank, v1, §4](https://hexagonmath.org/pdf/2611.00972v1#page=5).
- [AMV] J. Alman, M. Micha{\l}ek and V. Vassilevska Williams, [Upper and lower bounds for the universal asymptotic rank exponent, v1](https://hexagonmath.org/pdf/2611.01211v1), [§7, tangent halfspaces](https://hexagonmath.org/pdf/2611.01211v1#page=17).
- [YG] R. Yan and T. Gan, [A three-group formula for the universal asymptotic rank exponent of tensors, v1, Lemma 5.1](https://hexagonmath.org/pdf/2612.05934v1#page=20).
