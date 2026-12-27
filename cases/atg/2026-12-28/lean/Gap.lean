import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Normalized numerical consequences of the auxiliary-square bound
and exact polynomial certificates for the W comparison. No analytic
or tensor axioms are added. The input geometric inequality is explicit. -/
namespace Orchard

/-- r is log_q of the support size minus 1.  f is measured in log q units. -/
def SquareBound (r f : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → s ≤ 1/2 →
    f ≤ 4*(Real.sqrt ((1-s)^2+s^2) + s*r)

theorem strict_gap {r f : ℝ} (hm : -1 ≤ r) (hr : r < 1)
    (h : SquareBound r f) : f ≤ 4 - 3/4*(1-r)^2 ∧ f < 4 := by
  let s := (1-r)/4
  have h0 : 0 ≤ s := by dsimp [s]; linarith
  have h1 : s ≤ 1/2 := by dsimp [s]; linarith
  have he : Real.sqrt ((1-s)^2+s^2) ≤ 1-s+s^2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · nlinarith [sq_nonneg s]
    · nlinarith [sq_nonneg (s*(1-s))]
  have hb := h s h0 h1
  have hz : f ≤ 4 - 3/4*(1-r)^2 := by
    calc
      f ≤ 4 * ((1-s+s^2) + s*r) := by linarith
      _ = _ := by dsimp [s]; ring
  exact ⟨hz, lt_of_le_of_lt hz (by nlinarith [sq_pos_of_pos (sub_pos.mpr hr)])⟩

/-- Exact optimization used in equation (2) for nonnegative r. -/
theorem optimized_gap {r f : ℝ} (hm : 0 ≤ r) (hr : r ≤ 1)
    (h : SquareBound r f) : f ≤ 2*(r+Real.sqrt (2-r^2)) := by
  let d := Real.sqrt (2-r^2)
  have hsq : d^2 = 2-r^2 := Real.sq_sqrt (by nlinarith)
  have hd : 0 < d := Real.sqrt_pos.mpr (by nlinarith)
  have hrd : r ≤ d := by nlinarith
  let s := (1-r/d)/2
  have h0 : 0 ≤ s := by
    dsimp [s]; linarith [(div_le_one hd).mpr hrd]
  have h1 : s ≤ 1/2 := by
    dsimp [s]; linarith [div_nonneg hm hd.le]
  have he : Real.sqrt ((1-s)^2+s^2) = 1/d := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    unfold s
    field_simp
    nlinarith
  have hb := h s h0 h1
  rw [he] at hb
  calc
    f ≤ 4*(1/d+s*r) := hb
    _ = 2*(r+d) := by
      dsimp [s]
      field_simp
      nlinarith

theorem energy_gap (x : ℝ) :
    1521*(10*x^2+38)^2 - 1520*(39*x)^2 = 1521*(10*x^2-38)^2 := by ring

theorem energy_max (x : ℝ) :
    1520*(39*x)^2 ≤ 1521*(10*x^2+38)^2 := by
  rw [← sub_nonneg, energy_gap]
  positivity

theorem energy_equality (x : ℝ) :
    1520*(39*x)^2 = 1521*(10*x^2+38)^2 ↔ x^2 = 19/5 := by
  have h := energy_gap x
  constructor
  · intro he
    have hz : (10*x^2-38)^2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hz]
  · intro he
    have hz : 10*x^2-38 = 0 := by linarith
    rw [hz] at h
    linarith

theorem energy_interior :
    let x := Real.sqrt (19/5)
    19/10 < x ∧ x < 2 ∧ 1520*(39*x)^2 = 1521*(10*x^2+38)^2 := by
  let x := Real.sqrt (19/5)
  have hh : x^2 = 19/5 := Real.sq_sqrt (by norm_num)
  have hp : 0 ≤ x := Real.sqrt_nonneg _
  exact ⟨by nlinarith,by nlinarith,(energy_equality x).mpr hh⟩

theorem exact_witness :
    let p := fun x : ℚ => 39*x
    let q := fun x : ℚ => 10*x^2+38
    p 2 = 78 ∧ q 2 = 78 ∧ (27:ℚ)/4 < (19/10)^3 ∧
    p (39/20)-q (39/20) = 1/40 ∧
    p (39/20)/q (39/20) = 3042/3041 ∧ p (39/20) > q (39/20) := by
  norm_num


theorem equal_endpoints (A B z x : ℝ) :
    (A*z*(10*x^2+38)+B*(39*x))-(A*z*(39*x)+B*(10*x^2+38)) =
      (A*z-B)*(10*x-19)*(x-2) := by ring

theorem improved_example :
    let p := fun x : ℚ => 39*x
    let q := fun x : ℚ => 10*x^2+38
    let P := fun x : ℚ => 4*x^3*p x+27*q x
    let Q := fun x : ℚ => 4*x^3*q x+27*p x
    P 2 = 4602 ∧ Q 2 = 4602 ∧ (27:ℚ)/4 < (189/100)^3 ∧
    Q (189/100) - P (189/100) = 13959/250000000 ∧
    P (39/20) - Q (39/20) = 5319/80000 := by norm_num

end Orchard
