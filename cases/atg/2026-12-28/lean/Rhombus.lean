import Gap
import Mathlib.Tactic.LinearCombination

/-!
Algebraic steps for note B.  The CAT inequality at one point is an explicit
hypothesis of the calculation.
-/
namespace Orchard

theorem aspect_bound (s e : ℝ)
    (h : (2*(1+s))^2 + (2*(1-s))^2 ≤ 4*2*(1+e)^2) :
    s^2 ≤ 2*e+e^2 := by nlinarith

theorem diamond_weights (x y : ℝ) (h : |x| + |y| ≤ 1) :
    let a := (1+x^2-y^2)/2
    let u := (a+x)/2
    let v := (1-a+y)/2
    let w := (a-x)/2
    let z := (1-a-y)/2
    0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ z ∧
    u+v+w+z = 1 ∧ u-w = x ∧ v-z = y ∧
    u+w-x^2 = (1-x^2-y^2)/2 ∧ v+z-y^2 = (1-x^2-y^2)/2 := by
  have a := le_abs_self x
  have b := neg_le_abs x
  have c := le_abs_self y
  have d := neg_le_abs y
  have fact (r t : ℝ) (hr : |t| ≤ r) : t^2 ≤ r^2 :=
    sq_le_sq.mpr (le_trans hr (le_abs_self _))
  have ha := fact (1+x) y (by linarith)
  have hb := fact (1-x) y (by linarith)
  have hc := fact (1+y) x (by linarith)
  have hd := fact (1-y) x (by linarith)
  dsimp
  refine ⟨by nlinarith,by nlinarith,by nlinarith,by nlinarith,?_,?_,?_,?_,?_⟩ <;> ring

theorem equal_variance (A B e x y : ℝ)
    (h : A^2+B^2 = 2*(1+e)^2) :
    let a := (1+x^2-y^2)/2
    A^2*(a-x^2)+B^2*(1-a-y^2) = (1+e)^2*(1-x^2-y^2) := by
  dsimp
  linear_combination (1-x^2-y^2)/2 * h

/-- The symbols D, R, V, Y are already squared distances.
D is the squared distance to the endpoint, R the squared length of
the image of the short step, and V the Euclidean squared ray length. -/
theorem ray_defect (h D R V Y C : ℝ) (hh : 0 < h)
    (cat : C ≤ (1-h)*R + h*Y - h*(1-h)*D) :
    C/h^2 + (1-h)*(V-R/h^2) ≤ ((1-h)*(V-D)-((1-h)^2*V-Y))/h := by
  field_simp
  apply (div_le_div_iff₀ (by positivity) hh).mpr
  nlinarith [mul_le_mul_of_nonneg_right cat hh.le]

theorem area_loss (h : ℝ) : 1 - (1-17*h)^2 ≤ 34*h := by nlinarith [sq_nonneg h]

theorem extension_constants :
    Real.sqrt (1836:ℝ) + 40 < 100 ∧
    Real.sqrt (512*1890:ℝ) + Real.sqrt 1836 + 40 < 1100 := by
  have ha : Real.sqrt (1836:ℝ) < 43 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).mpr
    norm_num
  have hb : Real.sqrt (512*1890:ℝ) < 984 := by
    apply (Real.sqrt_lt (by norm_num) (by norm_num)).mpr
    norm_num
  constructor <;> linarith

end Orchard
