import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
Algebra in note F, sections 8 and 9. The formal input consists of the
two first-order estimates (21), the entropy bounds (23), the angle
identities and rational bounds (25). The geometric derivation of (21),
the entropy estimates, and the interval computations are separate.
All logarithms in the paper are binary. Here n = 1 / ln 2.
-/
namespace Orchard.Projection

/-- The normalized margin in (12) after the type bounds (15). -/
theorem flat_margin (r A R t d hd hv : ℝ) :
    (1+t+R)*r - (A*(2*r-2+hd-d) + (2*R-A)*(r-1+hv)) =
    A*(2+d-hd) + (2*R-A)*(1-hv) - (A+R-1-t)*r := by ring

/-- Grouping the costs of the two partial labels and four outer letters.
s is the sum of the four inner sides. h is the sum of the eight outer
distances. The full joint label lives on a segment of length a. -/
theorem pair_cost (S p r a s h : ℝ) :
    S*a + p/2*(s-2*a) + r/4*(h-s) =
    (S-p)*a + (p/2-r/4)*s + r/4*h := by ring

def margin (r t p w z T W₁ W₂ ug uf : ℝ) : ℝ :=
  r*(1+t) - 2*p*w*z - r*T + 2*W₁*ug + 2*W₂*uf

/-- The sum of the two putative failures (21) gives M ≤ 0. -/
theorem two_orientations (b c t r z p w R₁ R₂ ug uf : ℝ)
    (hn : b^2+c^2 = 1) (hw : t*(b+c)=p*w)
    (h₁ : r*(c^2+t*b^2) ≤ 2*t*b*((r+z)-(r-ug)) + R₁*(2*(r-ug)-r))
    (h₂ : r*(b^2+t*c^2) ≤ 2*t*c*((r+z)-(r-uf)) + R₂*(2*(r-uf)-r)) :
    margin r t p w z (R₁+R₂) (R₁-t*b) (R₂-t*c) ug uf ≤ 0 := by
  unfold margin
  linear_combination h₁ + h₂ - r*(1+t)*hn + 2*z*hw

def quadratic (x y q c₀ l₀ A E X Y C l D : ℝ) : ℝ :=
  c₀ + l₀*x + q^2*(A+E*x) + X*x^2 + Y*y^2 + 2*q*y*(C*x-l*D)

/-- In (23) the upper bound on z includes the conditional entropy loss.
The same quadratic lower bound on u is used on the two sides. -/
theorem insert_entropy
    (r t p w z T W₁ W₂ ug uf z₀ u₀ x y m l n : ℝ)
    (hp : 0 ≤ p*w) (h₁ : 0 ≤ W₁) (h₂ : 0 ≤ W₂)
    (hz : z ≤ z₀+2*m*x-(8*x^2+(5/2)*y^2)*n)
    (hg : u₀-l*(x+y)+2*(x+y)^2*n ≤ ug)
    (hf : u₀-l*(x-y)+2*(x-y)^2*n ≤ uf) :
    margin r t p w (z₀+2*m*x-(8*x^2+(5/2)*y^2)*n) T W₁ W₂
      (u₀-l*(x+y)+2*(x+y)^2*n) (u₀-l*(x-y)+2*(x-y)^2*n)
      ≤ margin r t p w z T W₁ W₂ ug uf := by
  unfold margin
  have hZ := mul_le_mul_of_nonneg_left hz hp
  have hG := mul_le_mul_of_nonneg_left hg h₁
  have hF := mul_le_mul_of_nonneg_left hf h₂
  linear_combination 2*hZ + 2*hG + 2*hF

set_option maxHeartbeats 1200000 in
/-- Expansion (24). v means 1/(1+w). Using v keeps q = 0 regular. -/
theorem expand_margin
    (r t p w T W₁ W₂ z₀ u₀ x y m l n R₀ q J D v : ℝ)
    (hw : 1-w=q^2*v) (hT : T=2*R₀-q^2*J)
    (hK : W₁+W₂=T-p*w) (hD : W₁-W₂=q*D) :
    margin r t p w (z₀+2*m*x-(8*x^2+(5/2)*y^2)*n) T W₁ W₂
        (u₀-l*(x+y)+2*(x+y)^2*n) (u₀-l*(x-y)+2*(x-y)^2*n)
    = quadratic x y q
        (r*(1+t)-2*p*z₀-2*r*R₀+2*(2*R₀-p)*u₀)
        (-4*p*m-2*l*(2*R₀-p))
        (2*p*(z₀+u₀)*v+(r-2*u₀)*J)
        (4*p*m*v-2*l*(p*v-J))
        ((16*p*w+4*(T-p*w))*n)
        ((5*p*w+4*(T-p*w))*n)
        (4*D*n) l D := by
  have he₁ : W₁ = (T-p*w+q*D)/2 := by linarith
  have he₂ : W₂ = (T-p*w-q*D)/2 := by linarith
  have hew : w = 1-q^2*v := by linarith
  unfold margin quadratic
  rw [he₁,he₂,hT,hew]
  ring

/-- Exact completion of the square in y. -/
theorem complete_in_y (x y q c₀ l₀ A E X Y C l D : ℝ) (hy : 0 < Y) :
    quadratic x y q c₀ l₀ A E X Y C l D =
     c₀ + l₀*x + q^2*((A-l^2*D^2/Y)+(E+2*l*D*C/Y)*x) +
       (X-q^2*C^2/Y)*x^2 + (Y*y+q*(C*x-l*D))^2/Y := by
  unfold quadratic
  field_simp
  ring

/-- A rational estimate without any floating point obligations. -/
theorem small_polynomial (x q : ℝ) (hq : q^2 ≤ 1/2) :
    0 < 5/10^12 - 1/10^9*|x| + 20*x^2 + q^2*(1/100-|x|/2) := by
  have hx : (|x|)^2=x^2 := sq_abs x
  have h4 : q^4 ≤ q^2/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg q)]
  have he : 0 ≤ (|x|-1/(2*10^9))^2 := sq_nonneg _
  have hf : 0 ≤ (76*|x|-q^2)^2 := sq_nonneg _
  nlinarith [sq_nonneg q]

/-- With the interval bounds in (25), the expression (24) is positive. -/
theorem angular_positive (x y q c₀ l₀ A E X Y C l D : ℝ)
    (hq : q^2 ≤ 1/2)
    (h0 : 5/10^12 < c₀) (h1 : |l₀| < 1/10^9)
    (hY : 11 < Y) (hX : 20 < X-q^2*C^2/Y)
    (hA : 1/100 < A-l^2*D^2/Y) (hE : |E+2*l*D*C/Y| < 1/2) :
    0 < quadratic x y q c₀ l₀ A E X Y C l D := by
  have hy : 0 < Y := by linarith
  rw [complete_in_y _ _ _ _ _ _ _ _ _ _ _ _ hy]
  have bound (b k : ℝ) (hb : |b| < k) : -(k*|x|) ≤ b*x := by
    have h : |b*x| ≤ k*|x| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hb.le (abs_nonneg x)
    exact (neg_le_neg h).trans (neg_abs_le _)
  have hb := bound _ _ h1
  have he := bound _ _ hE
  have hq' := mul_le_mul_of_nonneg_left (add_le_add hA.le he) (sq_nonneg q)
  have hx := mul_le_mul_of_nonneg_right hX.le (sq_nonneg x)
  have hs := div_nonneg (sq_nonneg (Y*y+q*(C*x-l*D))) hy.le
  linarith only [small_polynomial x q hq, h0, hb, hq', hx, hs]

set_option maxHeartbeats 1000000 in
/-- Under (23), (25) and the indicated metric identities, (21) is
impossible. The logarithm estimates and the geometric construction are
hypotheses here. No fixed angle or strict positivity of b or c is needed. -/
theorem projection_obstruction
    (b c t r z p w R₁ R₂ ug uf z₀ u₀ x y m l n R₀ q J D v : ℝ)
    (hn : b^2+c^2 = 1) (hwt : t*(b+c)=p*w)
    (hp : 0 ≤ p*w) (h₁ : 0 ≤ R₁-t*b) (h₂ : 0 ≤ R₂-t*c)
    (hz : z ≤ z₀+2*m*x-(8*x^2+(5/2)*y^2)*n)
    (hg : u₀-l*(x+y)+2*(x+y)^2*n ≤ ug)
    (hf : u₀-l*(x-y)+2*(x-y)^2*n ≤ uf)
    (hw : 1-w=q^2*v) (hT : R₁+R₂=2*R₀-q^2*J)
    (hD : (R₁-t*b)-(R₂-t*c)=q*D)
    (hq : q^2 ≤ 1/2)
    (h0 : 5/10^12 < r*(1+t)-2*p*z₀-2*r*R₀+2*(2*R₀-p)*u₀)
    (h1 : |-4*p*m-2*l*(2*R₀-p)| < 1/10^9)
    (hY : 11 < (5*p*w+4*(R₁+R₂-p*w))*n)
    (hX : 20 < (16*p*w+4*(R₁+R₂-p*w))*n -
          q^2*(4*D*n)^2/((5*p*w+4*(R₁+R₂-p*w))*n))
    (hA : 1/100 < 2*p*(z₀+u₀)*v+(r-2*u₀)*J -
          l^2*D^2/((5*p*w+4*(R₁+R₂-p*w))*n))
    (hE : |4*p*m*v-2*l*(p*v-J)+2*l*D*(4*D*n)/((5*p*w+4*(R₁+R₂-p*w))*n)| < 1/2) :
    ¬(r*(c^2+t*b^2) ≤ 2*t*b*((r+z)-(r-ug)) + R₁*(2*(r-ug)-r) ∧
      r*(b^2+t*c^2) ≤ 2*t*c*((r+z)-(r-uf)) + R₂*(2*(r-uf)-r)) := by
  rintro ⟨left,right⟩
  have nonpos := two_orientations b c t r z p w R₁ R₂ ug uf hn hwt left right
  have le0 := (insert_entropy r t p w z (R₁+R₂) (R₁-t*b) (R₂-t*c) ug uf
    z₀ u₀ x y m l n hp h₁ h₂ hz hg hf).trans nonpos
  have hk : R₁-t*b+(R₂-t*c)=R₁+R₂-p*w := by linarith only [hwt]
  rw [expand_margin r t p w (R₁+R₂) (R₁-t*b) (R₂-t*c)
    z₀ u₀ x y m l n R₀ q J D v hw hT hk hD] at le0
  exact (not_lt_of_ge le0)
    (angular_positive x y q _ _ _ _ _ _ (4*D*n) l D hq h0 h1 hY hX hA hE)


/-- If the four cosines are varied along two intersecting segments, their
row and column sums are nonpositive. Vanishing jumps in one direction
suffice to determine the two other limiting cosines. -/
theorem limiting_cosines (a b c d : ℝ) (h₁ : a+c=0) (h₂ : b+d=0)
    (h₃ : a+b≤0) (h₄ : c+d≤0) : b= -a ∧ c= -a ∧ d=a := by
  constructor
  · linarith
  constructor <;> linarith

theorem angle_coordinates (c b s : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hn : b^2+c^2=1) (hs : s^2=2) (hp : 0 < s) :
    let q := (c-b)/s
    let w := (c+b)/s
    w^2+q^2=1 ∧ q^2≤1/2 ∧ 1-w=q^2*(1/(1+w)) ∧ s*w=b+c := by
  dsimp
  have h1 : ((c+b)/s)^2+((c-b)/s)^2=1 := by
    field_simp
    nlinarith
  have hw : 0 ≤ (c+b)/s := div_nonneg (add_nonneg hc hb) hp.le
  refine ⟨h1,?_,?_,?_⟩
  · rw [div_pow,hs]
    nlinarith [mul_nonneg hc hb]
  · rw [← mul_div_assoc, mul_one, eq_div_iff (by linarith : 1+(c+b)/s ≠ 0)]
    nlinarith
  · field_simp
    ring

/-- The two identities regularized at q = 0, including both limiting
angles. Rᵢ are nonnegative inner side lengths. -/
theorem length_coordinates (p q w u R₀ R₁ R₂ T B : ℝ)
    (ht : T=R₁+R₂) (hp : 0<T) (hr : 0<R₀)
    (h₁ : R₁^2=R₀^2*(1+u*q*w)) (h₂ : R₂^2=R₀^2*(1-u*q*w))
    (hB : R₁*R₂=R₀^2*B) (hb : 0≤B) (hu : B^2=1-u^2*q^2*w^2) :
    T=2*R₀-q^2*(2*R₀^2*u^2*w^2/((1+B)*(2*R₀+T))) ∧
    R₁-R₂+p*q=q*(p+2*R₀^2*u*w/T) := by
  have sz : 0 < (1+B)*(2*R₀+T) :=
    mul_pos (by linarith) (by linarith)
  have ht2 : T^2=2*R₀^2*(1+B) := by
    rw [ht]
    linear_combination h₁+h₂+2*hB
  constructor
  · rw [eq_sub_iff_add_eq, add_comm T, ← eq_sub_iff_add_eq, ← mul_div_assoc, div_eq_iff sz.ne']
    linear_combination (1+B)*ht2 + 2*R₀^2*hu
  · rw [mul_add,← mul_div_assoc,← sub_eq_iff_eq_add',eq_div_iff hp.ne']
    rw [ht]
    linear_combination h₁-h₂

end Orchard.Projection
