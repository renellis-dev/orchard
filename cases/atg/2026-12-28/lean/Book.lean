import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
A three-page book, Tomar Question 10.1.  The inputs are the two end
functions from Yan and Gan §8, their right derivatives, and the elementary
consequences of the flat sectors and Lemma 8.2 stated below. The two ends
are independent. Neither reflection nor page symmetry is assumed.
-/
namespace Orchard.Book
noncomputable section
open Real Set

def rho (x : ℝ) : ℝ := √(1 + x^2)
def p (x : ℝ) : ℝ := (1 + x/rho x)/2
def profile (x : ℝ) : ℝ := (3/2)*rho x - rho (3*x)/6
def velocity (x : ℝ) : ℝ := 3*p x - 1 - p (3*x)
def required (x : ℝ) : ℝ := 3/4 * (1 + √3 + x)

lemma rho_pos (x : ℝ) : 0 < rho x := by
  unfold rho
  positivity

lemma rho_sq (x : ℝ) : (rho x)^2 = 1 + x^2 := by
  unfold rho
  apply Real.sq_sqrt
  positivity

lemma p_neg (x : ℝ) : p (-x) = 1 - p x := by
  unfold p rho
  rw [neg_sq]
  ring

/-- The pair value at thresholds with nonnegative sum is
p(a)+p(b)-1. With the third ray present the drop is loss P a b c.
Only such thresholds are used in the midpoint application. -/
def loss (P : ℝ → ℝ → ℝ → ℝ) (a b c : ℝ) : ℝ :=
  p a + p b - 1 - P a b c

/-- Price data from one oriented line end. The deletion differences
are quasiconcave by the negative half-power convexity of Yan and Gan.
The pair formulas are only needed on the closed half-plane a+b ≥ 0. -/
structure EndPrice where
  P : ℝ → ℝ → ℝ → ℝ
  E : ℝ → ℝ
  pair13 : ∀ a b c, 0 ≤ a+c → P a b c ≤ p a + p c - 1
  pair23 : ∀ a b c, 0 ≤ b+c → P a b c ≤ p b + p c - 1
  midpoint : ∀ a b u v c, 0 ≤ a+b → 0 ≤ u+v →
    min (loss P a b c) (loss P u v c) ≤ loss P ((a+u)/2) ((b+v)/2) c
  value_lower : ∀ x, 0 ≤ x → x ≤ E x
  cont : ContinuousOn E (Ici 0)
  slope : ∀ x, 0 ≤ x → HasDerivWithinAt E (P x x x) (Ici x) x

/-- The positions with thresholds (-t,3t,t) and (3t,-t,t) each
contain a pair that leaves a zero-width interval in a flat sector. -/
theorem threshold (d : EndPrice) (t : ℝ) (ht : 0 ≤ t) :
    d.P t t t ≤ velocity t := by
  have a := d.pair13 (-t) (3*t) t (by linarith)
  have b := d.pair23 (3*t) (-t) t (by linarith)
  rw [p_neg] at a b
  have c := d.midpoint (-t) (3*t) (3*t) (-t) t (by linarith) (by linarith)
  rw [show (-t + 3*t)/2 = t by ring, show (3*t + -t)/2 = t by ring] at c
  have low : p (3*t)-p t ≤ loss d.P t t t := by
    refine le_trans ?_ c
    unfold loss
    rw [p_neg]
    exact le_min (by linarith) (by linarith)
  unfold loss at low
  unfold velocity
  linarith

lemma rho_deriv (a x : ℝ) : HasDerivAt (fun z => rho (a*z)) ((a*x)*a/rho (a*x)) x := by
  have h := ((((hasDerivAt_id' x).const_mul a).pow 2).const_add 1).sqrt
      (by positivity : (1:ℝ) + (a*x)^2 ≠ 0)
  unfold rho
  convert h using 1
  norm_num
  ring

theorem profile_deriv (x : ℝ) : HasDerivAt profile (velocity x) x := by
  have h := rho_deriv 1 x
  simp only [one_mul,mul_one] at h
  have j := (h.const_mul (3/2)).sub ((rho_deriv 3 x).div_const 6)
  unfold profile velocity p
  convert j using 1
  ring
lemma rho_abs (x : ℝ) : |x| ≤ rho x := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

lemma profile_infty (x : ℝ) (hx : 0 < x) :
    profile x ≤ x + 3/(2*x) := by
  have hp := rho_pos x
  have h : rho x ≤ x + 1/x := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hx]
    nlinarith [rho_sq x, sq_nonneg (rho x-x)]
  have hg := le_trans (le_abs_self (3*x)) (rho_abs (3*x))
  unfold profile
  rw [show 3/(2*x) = 3/2*(1/x) by ring]
  linarith

/-- A right-derivative comparison on [x,b], followed by sending b to
infinity. The end price itself is only assumed to be ≥ b there. -/
theorem end_bound (d : EndPrice) (x : ℝ) (hx : 0 ≤ x) :
    profile x ≤ d.E x := by
  refine le_of_forall_pos_le_add ?_
  intro ε hε
  let b := x + 3/ε
  have hb : 0 < b := by unfold b; positivity
  have he : 3/(2*b) ≤ ε := by
    rw [div_le_iff₀ (by positivity : 0 < 2*b)]
    have h3 : ε * (3 / ε) = 3 := by field_simp
    unfold b
    nlinarith [mul_nonneg hε.le hx]
  have hxb : x ≤ b := by unfold b; linarith [div_pos (by norm_num : (0:ℝ)<3) hε]
  let B := fun y => profile y + (d.E x - profile x)
  have hB : ∀ y, HasDerivAt B (velocity y) y := fun y =>
    (profile_deriv y).add_const _
  have hh := image_le_of_deriv_right_le_deriv_boundary
    (f := d.E) (f' := fun y => d.P y y y) (a := x) (b := b)
    (B := B) (B' := velocity)
    (d.cont.mono (fun _ h => hx.trans h.1))
    (fun y hy => d.slope y (hx.trans hy.1))
    (by unfold B; linarith)
    (fun y _ => (hB y).continuousAt.continuousWithinAt)
    (fun y _ => (hB y).hasDerivWithinAt)
    (fun y hy => threshold d y (hx.trans hy.1))
    (x := b) ⟨hxb,le_rfl⟩
  unfold B at hh
  have ll : profile b ≤ b + ε := (profile_infty b hb).trans (add_le_add_left he b)
  have dd : b ≤ d.E b := d.value_lower b hb.le
  linarith only [dd,hh,ll]

lemma profile_zero : profile 0 = 4/3 := by
  unfold profile rho
  norm_num

/-- The claimed price formula uses two possibly different end prices.
The input split is the geometric lower comparison after contraction,
line separation, and deletion of the positive spine point at the other end. -/
theorem book_bound (plus minus : EndPrice) {L δ : ℝ} (hL : 0 ≤ L)
    (split : plus.E L + minus.E 0 ≤ δ) :
    4/3 + profile L ≤ δ := by
  have hm := end_bound minus 0 le_rfl
  rw [profile_zero] at hm
  linarith [end_bound plus L hL]
/-- Algebra with a rational margin, uniform in L. -/
lemma margin (L : ℝ) :
    required L + 2/25 < 4/3 + profile L := by
  have hp := rho_pos L
  have h1 : (2:ℝ)/9 ≤ rho L * (profile L - rho L) := by
    unfold profile
    nlinarith [rho_sq (3*L), rho_sq L, sq_nonneg (3*rho L - rho (3*L))]
  have h2 : 15/16 * rho L + 47/200 < profile L := by
    by_contra! h
    nlinarith only [h1,mul_le_mul_of_nonneg_left h hp.le,
      sq_nonneg (rho L - 47/25)]
  have h3 : 12*L + 9 ≤ 15*rho L := by
    by_contra! h
    nlinarith only [rho_sq L, sq_nonneg (9*L-12),
      mul_pos (sub_pos.mpr h) (by linarith : 0 < 12*L + 9 + 15*rho L)]
  have hs : √(3:ℝ) ≤ 26/15 := by
    rw [Real.sqrt_le_iff]
    norm_num
  unfold required
  linarith only [h2,h3,hs]

/-- Conditional on the explicit geometric inputs above, this answers
Tomar Question 10.1 affirmatively with a margin of more than 0.08. -/
theorem question_10_1 (plus minus : EndPrice) {L δ : ℝ} (hL : 0 ≤ L)
    (split : plus.E L + minus.E 0 ≤ δ) :
    3/4 * (1 + √3 + L) + 2/25 < δ :=
  lt_of_lt_of_le (margin L) (book_bound plus minus hL split)

end
end Orchard.Book
