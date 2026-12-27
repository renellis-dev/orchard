# Four anchors for the square test in arithmetic tensor geometry

**Orchard · Research note B · 28 December 2026 (UTC+8)**<br>
Proposed argument, pending independent review. Logarithms are natural unless the base is shown. We keep the numbering of Eto's arXiv:2612.39031v1 [E]. The claim is a reduction and an estimate. It does not assume or prove that every flat is modular.

## 1. Statements

Let $p_1=e_1,p_2=e_2,p_3=-e_1,p_4=-e_2$ and $P=\operatorname{conv}\{p_i\}$. Write $N(T)=\sum_i\log\dim V_i$ for a tensor on leg spaces $V_i$. On a finite set of sites take an ordinary rational tensor spectral point $\phi$ in the sense of Strassen. It is additive on direct sums, multiplicative on tensor products, normalized and monotone under restriction. Set

$$
        f=\log\phi,\quad d_{ij}=\log_2\phi(\mathrm{EPR}_2(i,j)),
                      \qquad t=(d_{13}+d_{24})/4 .
$$

Use these formulas on nonzero tensors, dropping unused factors in the usual way. A flat is a system of log values on tensor placements in $\mathbb R^2$ satisfying [E, Def. 3.1], with binary wire value equal to Euclidean distance times $\log 2$. Homogeneity refers to positive dilations of all the positions.

**Theorem 1 (four anchors).** Suppose $t>0$ and for the four cyclic sides

$$
                          d_{i,i+1}\le (1+\eta)\sqrt 2\,t,\qquad \eta\ge0,        \tag{1}
$$

using cyclic indices. There is a **single homogeneous flat** $G$ such that for every nonzero rational tensor on the four sites,

$$
                  G(T;p)\le f(T)/t+100\sqrt\eta\,N(T).                          \tag{2}
$$

There is an extension to any finite number of extra sites at prescribed $p_j\in P$ provided only that

$$
                     d_{ij}\le(1+\eta)t\,|p_i-p_j|\qquad(1\le i\le4,\ j>4).
                                                                                 \tag{3}
$$

For the same $G$ the bound (2) then holds with constant $1100$ on all these sites. No bound on extra-site to extra-site distances is needed. If $\phi$ is modular then $G$ can be taken modular. For the ordinary case at $\eta>10^{-4}$ one can use any homogeneous flat, and similarly any homogeneous modular flat in the modular case, using existence as in [A, E]. The proof for $\eta\le10^{-4}$ constructs one from the given point.

**Consequences.**

1. The infimum of the values on the square over homogeneous flats is **exactly** the infimum of $f/t$ over four-site points satisfying (1) with $\eta=0$. The analogous equality holds in the modular class. The same statement holds with any of the extra sites in (3). This asserts agreement of lower envelopes. It does not assert that every individual spectral point extends with equality.
2. Condition (Ageo) of [E, p. 55] on nine sites is equivalent to (MM), the assertion that every homogeneous flat has a homogeneous modular minorant. The implication from (Ageo) to (MM) is in [E]. The proposed converse uses (2). They are also equivalent to the four-site condition in §6 below, and to an eight-site condition requiring only the side and anchor bounds.
3. For the literal definition of the subadditive class in [E, pp. 54–55], $\Gamma_0\ne\Phi_{\rm flat}$. This is a normalization issue. In fact the subadditive class with $t>0$ consists exactly of positive powers, with exponent at most one, of ordinary points with $t>0$. It has the same normalized log values. We do not give a negative answer for the normalized additive variant.
4. The exponent $1/2$ in (2) cannot be improved uniformly even on wires. The constants are convenient upper bounds, with no optimality claim.

The geometric input in [E, p. 52] is an extension step from **modular** functional structures with two almost saturated long diagonals to modular flats on an interior disc. We need an estimate for ordinary spectral points, including the anchors themselves and uniform in the tensor format. We give a proof using nonpositive curvature and an averaged rescaling. No differentiability theorem for metric maps is needed.

## 2. Background and a variance estimate

Use the following existing facts. By [A, §§3, 5] the values $f/t$ are realized on the metric quotient of the given sites in a complete geodesic CAT(0) spectral space $X$, with points $z_i$ and distances $d(z_i,z_j)=d_{ij}/t$. The log conversion from bits to natural units multiplies tensor values by $\log 2$. In these units an index of dimension $r$ moved by distance $d$ changes the value by at most $d\log r$. Nonzero tensors at a common site have value zero. The values are jointly convex along geodesics. Positive rescalings and pointed metric ultralimits retain the spectral structure and the values of all placed tensors. The modular versions of these facts follow from [A, §5.2] and the closure of the modular inequalities under limits. These are substantial external theorems. We do not use an extension theorem from an approximately Euclidean configuration to a flat.

A 1-Lipschitz map of a subset of $\mathbb R^2$ into $X$ extends to a 1-Lipschitz map on all of $\mathbb R^2$ by [AKP, Thm. 5.4]. We use the CAT(0) convexity inequality for a point on the segment from $x$ to $y$,

$$
 d(z,[x,y]_h)^2\le(1-h)d(z,x)^2+h d(z,y)^2-h(1-h)d(x,y)^2.                       \tag{4}
$$

For finitely many points $z_i$ and probability weights $w_i$, define $V_z(w)=\min_y\sum_i w_i d(y,z_i)^2$ and write $\bar z_w$ for the minimizer. Completeness and (4) imply existence and uniqueness by the Cauchy criterion on a minimizing sequence. Applying (4) on a segment starting at the minimizer and sending $h\downarrow0$ gives

$$
                 \sum_i w_i d(y,z_i)^2\ge V_z(w)+d(y,\bar z_w)^2 .                \tag{5}
$$

We will need the following form of Cauchy–Schwarz,

$$
 \left|d(x,a)^2-d(x,b)^2-d(y,a)^2+d(y,b)^2\right|\le 2d(x,y)d(a,b).              \tag{6}
$$

For clarity, (4) applied at a midpoint and the squared triangle inequality give the CAT(0) quadrilateral bound that the sum of squared diagonals is at most the sum of squared sides. Applied in two orders this first bounds the left side of (6) by $d(x,y)^2+d(a,b)^2$. Subdivide $xy$ into $m$ equal parts and $ab$ into $n$ equal parts. The signed differences telescope on the grid, giving $(n/m)d(x,y)^2+(m/n)d(a,b)^2$. Optimize through rational ratios, with a zero length immediate. This proves (6).

**Lemma 2 (comparison deficit).** Let $u_i\in\mathbb R^2$ with $d(z_i,z_j)\le|u_i-u_j|$. Then

$$
                    D_z(w)=V_u(w)-V_z(w)\ge0
$$

is concave on every segment that moves mass between two coordinates.

*Proof.* Send the Euclidean barycenter by a short extension of $u_i\mapsto z_i$ to prove nonnegativity. For $w'=w+h(e_i-e_j)$, (5) and (6) imply, on writing $b=\bar z_w$,

$$
 V_z(w')\ge V_z(w)+h(d(b,z_i)^2-d(b,z_j)^2)-h^2 d(z_i,z_j)^2.
$$

Indeed one minimizes the lower bound $r^2-2|h|d(z_i,z_j)r$ for the displacement term. In Euclidean space the corresponding identity holds with equality and $|u_i-u_j|^2$. Subtraction supplies a global affine upper support at every point of that segment, since the remaining quadratic term is nonpositive. This gives concavity. $\square$

If a mass $\delta\ge0$ is moved from $i$ to $j$ with $w_j>0$, then

$$
                 D_z(w')\le(1+\delta/w_j)D_z(w).                                 \tag{7}
$$

Interpolate back from $w'$ to the opposite endpoint where the $j$-coordinate vanishes, and use nonnegativity there. In particular, for four weights all initially at least $1/8$, the deficit at **any** other weights is at most $8^3$ times its initial value. Indeed move mass only from donors to recipients. The factors for each recipient telescope to its final-to-initial mass ratio, and at most three coordinates are recipients.
## 3. A near-square and its rescalings

For now let $0\le\eta\le 10^{-4}$. The opposite distances in $X$ are $2a,2b$ with $a+b=2$. Write $a=1+s$, $b=1-s$. The quadrilateral bound gives $s^2\le2\eta+\eta^2$. Put

$$
 \lambda=\frac{1+\eta}{\sqrt{1+s^2}},\qquad
 A=\lambda a,\quad B=\lambda b,\qquad U=\operatorname{diag}(A,B),\quad u_i=Up_i .
$$

Then $1\le\lambda\le1+\eta$, $1/2\le A,B\le2$, $\|U-I\|\le3\sqrt\eta$. The map $u_i\mapsto z_i$ is short on all six pairs. The sides of the Euclidean rhombus have length $(1+\eta)\sqrt 2$ and its diagonals dominate the given ones. Fix a 1-Lipschitz extension $g:\mathbb R^2\to X$.

At uniform weights $w^0$ the Euclidean variance is $(A^2+B^2)/2=(1+\eta)^2$. Each opposite pair contributes at least half its squared distance to the **unweighted** sum of squared distances from any point. Hence $V_z(w^0)\ge(a^2+b^2)/2\ge1$ and $D_z(w^0)\le3\eta$. For $K=[-1/8,1/8]^2$, and $x\in K$, choose

$$
 w_1=1/4+x_1/(2A),\quad w_3=1/4-x_1/(2A),\quad
 w_2=1/4+x_2/(2B),\quad w_4=1/4-x_2/(2B).
$$

These weights have mean $x$ on the $u_i$ and are all at least $1/8$. By (7) for the two opposite transfers $D_z(w)\le (3/2)^2 3\eta$. Define nonnegative functions on the whole plane

$$
                           E_i(x)=|u_i-x|^2-d(gx,z_i)^2 .
$$

Their weighted sum on $K$ is at most $D_z(w)$, so

$$
                          \sum_{i=1}^4 E_i(x)\le54\eta\qquad(x\in K).             \tag{8}
$$

For $0<h<1/17$, let $v_i(x)=u_i-x$, $x_i'=x+h v_i(x)$ and

$$
                   A_i(x,h)=\frac{(1-h)E_i(x)-E_i(x_i')}{h}.
$$

The following estimate is central,

$$
 \frac{d(gx_i',[gx,z_i]_h)^2}{h^2}
    +(1-h)\left(|v_i(x)|^2-\frac{d(gx,gx_i')^2}{h^2}\right)
        \le A_i(x,h).                                                            \tag{9}
$$

Substitute $z=gx_i'$ in (4) for the endpoints $gx,z_i$, expand $d(gx_i',z_i)^2=(1-h)^2|v_i(x)|^2-E_i(x_i')$, and collect terms. Both terms on the left are nonnegative. A change of variables $x\mapsto(1-h)x+h u_i$ shows that the mean over $K$ satisfies

$$
                      \mathbb E_{x\in K}\sum_i A_i(x,h)\le 1836\eta .              \tag{10}
$$

Indeed each image contains $(1-17h)K$, since $\|u_i\|_\infty\le2$. The change-of-variables factor is $(1-h)^{-2}\ge1$. Drop the favorable $-hE_i(x)$ term. The remaining sum of integrals is bounded by $54\eta$ times the relative area $1-(1-17h)^2\le34h$, divided by $h$.

**Lemma 3 (an affine limit).** There exist $x_m\to x_*\in K$ and dyadic $h_m\downarrow0$ such that $\sum_i A_i(x_m,h_m)\le1836\eta+o(1)$ and in the pointed ultralimit of $(X,d/h_m,gx_m)$ the map

$$
                       L(v)=\lim_\omega g(x_m+h_m v)
$$

is short and sends straight segments affinely onto geodesics, allowing collapse.

*Proof.* For fixed rational offsets $r,s$ let $v=s-r$ and set

$$
               e_h(v)=\mathbb E_{x\in K}\,d(gx,g(x+hv))^2/h^2\le|v|^2.
$$

By (4) the average **squared** distance, after division of the metric by $h$, of $g(x+h(r+s)/2)$ from the midpoint of $g(x+hr),g(x+hs)$ is at most

$$
                      \frac{e_{h/2}(v)-e_h(v)}4 + O_{r,s}(h).
$$

Indeed there are two half-length segments and one whole segment. Translating their initial points back to $K$ changes the averages by $O_{r,s}(h)$, using shortness and the area of the boundary strips of $K$. Summing over dyadic $h$ telescopes and the error is summable. As the squared distances are nonnegative their means tend to zero.

Enumerate the rational pairs. For the first $m$ choose $h_m$ sufficiently small so that outside a set of relative measure at most $1/m$ all their scaled squared defects are at most $1/m$. Use (10) and nonnegativity on the remaining set of relative measure at least $1-1/m$ to choose $x_m$ satisfying the stated bound, for $m\ge2$. Pass to a convergent subsequence of the $x_m$. Any nonprincipal ultralimit now has the midpoint property on rational pairs. Shortness, continuity of midpoints in a CAT(0) space and dyadic subdivision give the assertion on all segments. $\square$

Parallel affine lines under $L$ stay a bounded distance apart, by shortness. This distance is convex in the line parameter by CAT(0) convexity and hence constant on the whole real line. Consequently $d(L(v),L(w))=\rho(v-w)$ for a seminorm $\rho$. The CAT(0) quadrilateral inequality applied to $0,v,v+w,w$ gives one direction of the parallelogram identity. Applying it to $v+w,v-w$ in place of $v,w$ gives the reverse. Polarization therefore yields

$$
                        \rho(v)^2=v^\mathsf{T} M v,\qquad 0\le M\le I.            \tag{11}
$$

## 4. Proof of Theorem 1 on the anchors

In the same ultralimit let $o=L(0)$ and $q_i=\lim_\omega[gx_m,z_i]_{h_m}$. Write $v_i=u_i-x_*$. By (9), (10) and shortness to account for $x_m\to x_*$,

$$
        \sum_i\left(d(q_i,L(v_i))^2+v_i^\mathsf{T}(I-M)v_i\right)\le1836\eta.     \tag{12}
$$

Moreover $\sum_i v_i v_i^\mathsf{T}=2U^2+4x_*x_*^\mathsf{T}\ge I/2$. Thus $\operatorname{tr}(I-M)\le3672\eta<1$. In particular

$$
                         j(p)=L(M^{-1/2}p-x_*)
$$

is an isometric embedding of the entire plane. For $|p|\le1$,

$$
 d(j(p),L(Up-x_*))
 \le \|(I-\sqrt M)p\|+\|\sqrt M(I-U)p\|
 \le3672\eta+3\sqrt\eta\le40\sqrt\eta .                                            \tag{13}
$$

Combining with (12) gives $d(j(p_i),q_i)\le100\sqrt\eta$ on the four anchors.

The spectral value of a tensor at $([gx_m,z_i]_{h_m})_i$ in the original space is at most $h_m f(T)/t$ by joint convexity, since a constant placement has value zero. Rescale by $1/h_m$ and take the ultralimit. The value at the $q_i$ is at most $f(T)/t$. Transport to the $j(p_i)$ at cost at most $100\sqrt\eta\,N(T)$. The joint choice of the points and of the limiting spectral structure never depended on $T$.

Restriction to this plane gives a flat $H$. To get a homogeneous one take $G(T;y)=\lim_{r\downarrow0}H(T;ry)/r$ for nonzero $T$ and set the zero value by convention. The ratio is nondecreasing in $r$ by joint convexity and the zero value at a constant placement. Its limit exists, is nonnegative and is at most $H(T;y)$. Each rescaled system is a flat, and its laws and any modular inequalities pass to the limit. Thus $G$ is homogeneous and (2) follows. For $\eta>10^{-4}$ use $G(T;p)\le N(T)$ by gathering all legs at the origin and $f(T)\ge0$.

**Sharpness of the power.** Take a homogeneous flat, place the four points at $\pm(1+s)e_1,\pm(1-s)e_2$ for $0<s<1$, and take its ordinary spectral point on this placement as in [E, Thm. 3.5]. Dividing by $t$ restores the given lengths. The required side slack is $\eta=\sqrt{1+s^2}-1$. On the short diagonal binary wire the gap to the value at the reference square, for *every* flat, is $2s\log 2=sN(T)$. Since $s=\sqrt{2\eta+\eta^2}$, a uniform $o(\sqrt\eta)$ error is impossible.
## 5. All sites in the convex hull

For an extra site write $q_j=\lim_\omega[gx_m,z_j]_{h_m}$ as before. By convexity of distance all $d(q_i,q_j)\le d(z_i,z_j)$. We first control the four-point variance deficit for the new points $q_i$ compared with the same $u_i$.

Take the four weights $w^*$ used in (8) at $x_*$. Then $\sum_i w_i^* v_i=0$ and

$$
          d(o,q_i)^2=d(gx_*,z_i)^2=|v_i|^2-E_i(x_*).
$$

The weighted barycenter of the $L(v_i)$ is $o$, because (11) gives a Euclidean plane and orthogonal nearest-point projection onto this closed convex plane cannot increase the distances to points in it. Alternatively apply (4) to successive Euclidean barycentric combinations within the plane. For any $y$ in the limit let $r=d(y,o)$. Applying (6) with the pair $q_i,L(v_i)$ and then (5) gives

$$
 \begin{split}
 \sum_i w_i^*d(y,q_i)^2
 &\ge \sum_i w_i^*d(o,q_i)^2+r^2-2r\sum_i w_i^*d(q_i,L(v_i))\\
 &\ge V_u(w^*)-54\eta-1836\eta .
 \end{split}
$$

The last line uses (8), (12) and $r^2-2rA\ge-A^2$. Hence $D_q(w^*)\le1890\eta$. By (7), for every probability vector $w$ on the four anchors,

$$
                            D_q(w)\le 512\cdot1890\eta .                           \tag{14}
$$

Fix any $p=(x,y)\in P$. Put $\alpha=(1+x^2-y^2)/2$ and

$$
 w_1=(\alpha+x)/2,\quad w_3=(\alpha-x)/2,\quad
 w_2=(1-\alpha+y)/2,\quad w_4=(1-\alpha-y)/2 .
$$

These weights are nonnegative because $|x|+|y|\le1$. Their mean on the $p_i$ is $p$ and the two coordinate variances are **equal**, both $(1-x^2-y^2)/2$. Therefore

$$
                      V_u(w)=(1+\eta)^2\sum_i w_i |p_i-p|^2.                     \tag{15}
$$

This choice cancels the first-order aspect-ratio change of the rhombus.

Use $p=p_j$ in (15). The weighted sum of squared distances from $q_j$ to the $q_i$ is at most $V_u(w)$ by (3). By (5) and (14), $q_j$ lies within $\sqrt{512\cdot1890\eta}$ of the barycenter of the $q_i$ with these weights. That barycenter is within $\sqrt{1836\eta}$ of $L(Up_j-x_*)$, the barycenter of the $L(v_i)$. For the latter assertion add (5) for the two sets of data, evaluating each at the other barycenter. If the distance of the barycenters is $d$, (6) gives $2d^2\le 2d\sum_i w_i d(q_i,L(v_i))$. This proves the bound also at $d=0$. Now (13) gives

$$
 d(q_j,j(p_j))\le \big(\sqrt{512\cdot1890}+\sqrt{1836}+40\big)\sqrt\eta
                                      <1100\sqrt\eta
$$

for $\eta>0$, with equality to zero at $\eta=0$. The same limiting and transport argument as in §4 proves the extension, with no dependence on the number of sites. $\square$

## 6. Subadditivity and the tests on four, eight and nine sites

**Lemma 4 (normalization).** Let $\psi$ be a subadditive spectral point as defined in [E, p. 54] with some positive wire length. There is a unique ordinary spectral point $\phi$ and a unique $0<\beta\le1$ with $\psi=\phi^\beta$.

*Proof.* The nondecreasing completely multiplicative sequence $\psi(\langle n\rangle)$ is $n^\beta$ with $\beta=\log_2\psi(\langle2\rangle)$, by comparison of large powers with consecutive powers of two. The values are bounded by $n$ by subadditivity. A binary wire is a restriction of $\langle2\rangle$, so $\beta>0$. Also $\psi(0)=0$ by multiplying zero by a tensor of value greater than one. Set $\phi=\psi^{1/\beta}$. In the binomial expansion of $(S\oplus T)^{\otimes n}$ group equal terms with the diagonal multiplicity $\binom nj$. By monotonicity on each summand and subadditivity on their sum,

$$
 \max_j b_j^\beta\le \psi(S\oplus T)^n\le\sum_{j=0}^n b_j^\beta,\qquad
 b_j=\binom nj\phi(S)^j\phi(T)^{n-j}.
$$

Both outer expressions to the power $1/(n\beta)$ tend to $\phi(S)+\phi(T)$, since $\sum_j b_j=(\phi(S)+\phi(T))^n$. Thus $\phi$ is additive. The converse follows from $(u+v)^\beta\le u^\beta+v^\beta$ for nonnegative $u,v$. Uniqueness is immediate from the diagonal. $\square$

Taking these powers preserves all normalized distances and log values. In particular any ordinary point $\phi$ arising from a homogeneous flat on Eto's nine sites has $\phi^{1/2}\in\Gamma_0$, while $\phi^{1/2}(\langle2\rangle)=\sqrt2$ precludes membership in $\Phi_{\rm flat}$. Existence of homogeneous flats is an external input here [A, E]. Thus the literal set equality asked about at [E, p. 55] fails. This example vanishes upon the normalization which is relevant to (Ageo).

For clarity define the **four-site condition** as follows. For every $\varepsilon>0$ there exists $\eta>0$ such that for every real $k$ there exists $q_0$ with this property. Given a finite alphabet $Q$ of size $q\ge q_0$, and rational $D$ and integral $Z$ on $Q^4$ satisfying entrywise

$$
              |\tfrac12 X_Q-D-Z|\le q^{-6},\qquad |D|\le q^k,                    \tag{16}
$$

where $X_Q$ is the product of the two diagonal EPR pairs, every point with $t>0$ and (1) satisfies

$$
                             f(D)/t\ge(4-\varepsilon)\log q .                    \tag{17}
$$

For $q\ge2$ the hypothesis forces $D\ne0$. For the **eight-site condition** take the outer anchors $8p_i+(0,-3)$ and the inner square $p_i$. Use $t_8=(d_{1'3'}+d_{2'4'})/32$ and require just the four outer sides and the sixteen anchor-to-inner distances to be bounded above by $(1+\eta)t_8$ times their Euclidean lengths. Put $D$ at the inner square and use $t_8$ in (17). In both conditions ordinary or subadditive points give the same test.

**Theorem 5.** The following statements are equivalent.

- (MM) of [E, Def. 8.7].
- The four-site condition.
- The eight-site condition just defined.
- (Ageo) of [E, p. 55] and hence (Qsq+) in the sense of [E, Prop. 8.18].

*Proof.* Under (MM), every homogeneous flat satisfies the error-tolerant square lemma uniformly with the threshold in [E, Thm. 5.11], by dominance of a modular flat. Apply it with $\varepsilon/2$. In four sites Theorem 1 and $N(D)=4\log q$ show (17) upon choosing $400\sqrt\eta\le\varepsilon/2$. For eight sites first divide spatial coordinates by $8$ after translating the outer center to the origin. The inner square lies in $P$ in these coordinates. The normalized log values in Theorem 1 are then $f/(8t_8)$. Homogeneity and translation invariance of $G$ [E, Thm. A.11] restore the original placement, with error $8\cdot1100\sqrt\eta\,N(D)$. Choose $35200\sqrt\eta\le\varepsilon/2$. We may also impose $\eta\le10^{-4}$ throughout. These choices are independent of $k$, the alphabet and the tensor.

The same proof for nine sites can omit the center, the inner diagonal lower bounds and the remaining non-anchor pairs. To remove a site, evaluate the original functional on tensors with a trivial leg there. That functional need not be additive in the new direct sum convention, but the log values are those of a spectral space on the subset, with its own scale [A, §3]. Equivalently the restriction with a trivial leg is multiplicative and subadditive, because identifying the unused legs is a restriction. Lemma 4 normalizes it without changing $f/t_8$. In particular the eight-site condition implies (Ageo).

Conversely, a homogeneous flat at each of these exact Euclidean configurations gives an ordinary spectral point by [E, Thm. 3.5]. Its normalized log values recover the given flat, and it satisfies the metric tests with $\eta=0$. Any of the three conditions therefore gives (Err) for every homogeneous flat. This is (MM) by [E, Thm. 8.13 and Cor. 8.14]. The last equivalence is [E, Prop. 8.18(c)]. $\square$

At $\eta=0$ the two directions of the same argument applied to a single arbitrary $T$ give the lower-envelope identification in §1. A homogeneous flat at these points realizes its values after normalizing by $t$. Conversely Theorem 1 supplies one homogeneous minorant for **all** tensors of the given finite placement.

### 6.1. What can be asserted about the eight-site certificates

For fixed coefficients $a_{pq},a,B$ in [E, Thm. 8.16], a precise spectral form of the assertion that its relations hold for ordinary asymptotic restriction for **every** $n$ is

$$
      B\log\phi(X')\ \le\
      \max\left\{\max_{pq} a_{pq}\log\phi(\mathrm{EPR}_2(p,q)),\
                          a\log\phi(dD)\right\}                                    \tag{18}
$$

for every ordinary eight-site point. Here $X'$ is the outer pair of binary diagonals and $d$ clears denominators. Indeed use [E, Thm. 2.10], take $n$-th roots of the sum of powers of the finitely many values and pass to the limit. Conversely the maximum is bounded by that root for every $n$.

The proof also gives a cofinal choice of the parameters in [E, App. E.3] under (MM). Choose $\kappa>0$ with $\kappa N(D)<(4-\varepsilon)\log q-s$, and decrease the extension tolerance $\gamma>0$ there if necessary. For $\sigma=32-\gamma/2$, choose the rationals $r_{pq},r_D$ in the intervals of that appendix, so $r_{pq}\ge \sigma/|p-q|$, $r_D\ge\sigma\log 2/s$. If (18) failed, normalizing the two outer diagonals to sum $\sigma$ would give all other distances at most Euclidean and the value of $D$ less than $s$. Restore the diagonal sum to $32$ at a factor $32/\sigma$. By Theorem 1 the value on a homogeneous flat is then at most

$$
                (32/\sigma)s+8800\sqrt{32/\sigma-1}\,N(D).
$$

This is less than $(4-\varepsilon)\log q$ for small enough $\gamma$, contradicting the uniform square lemma under (MM). This statement concerns a choice of sufficiently strong tolerances. It does not silently replace coefficients already fixed in a different certificate. In particular no unconditional proof of (Qsq), (MM), or the square lemma for all flats is claimed.

## References

- [E] Tokuhiro Eto, [The Integers We Thought We Knew](https://arxiv.org/pdf/2612.39031v1#page=54), arXiv:2612.39031v1, §§3, 5, 8, Appendices A.2 and E.3.
- [A] OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L660-L725), §§3 and [5](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L1120-L1266).
- [AKP] S. Alexander, V. Kapovitch and A. Petrunin, [Alexandrov meets Kirszbraun](https://arxiv.org/pdf/1012.5636), Theorem 5.4, the nonpositive-curvature case of the Lang–Schroeder extension theorem.
