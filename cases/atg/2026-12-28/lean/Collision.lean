import Gap
import Mathlib.Tactic.IntervalCases

/-!
Algebraic parts of note F. This file checks the deficit, exclusion of
a smaller summand, the short-segment cost identity, elementary counting
and strict integer comparisons. The tensor, probabilistic and CAT(0)
arguments are not assumptions added to the logic.
-/
namespace Orchard

/-- Four arbitrary letters come from an inner joint label.
    D is log(m*n), b bounds the support logarithm. -/
theorem sparse_deficit (D e b f : ℝ)
    (hD : 0 < D) (he : 0 < e) (heD : e ≤ D) (hb : b ≤ D-e)
    (copy : ∀ s : ℝ, 0 ≤ s → s ≤ 1/2 →
      f ≤ 4*s*b + 2*(Real.sqrt ((1-s)^2+s^2)-s)*D) :
    f ≤ 2*D - 3*e^2/(2*D) := by
  let s := e/(2*D)
  have h0 : 0 ≤ s := by unfold s; positivity
  have h1 : s ≤ 1/2 := by
    unfold s
    rw [div_le_iff₀ (by positivity : (0:ℝ)<2*D)]
    linarith
  have hroot : Real.sqrt ((1-s)^2+s^2) ≤ 1-s+s^2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · nlinarith [sq_nonneg s]
    · nlinarith [sq_nonneg (s*(1-s))]
  calc
    f ≤ _ := copy s h0 h1
    _ ≤ 4*s*(D-e)+2*((1-s+s^2)-s)*D := by
      have hb' := mul_le_mul_of_nonneg_left hb h0
      have hs := mul_le_mul_of_nonneg_right hroot hD.le
      nlinarith
    _ = _ := by unfold s; field_simp; ring

theorem exclude_remainder (diag retained error price : ℝ)
    (sum_law : diag ≤ max retained error + price)
    (small : error + price < diag) : diag - price ≤ retained := by
  rcases le_total retained error with h | h
  · rw [max_eq_right h] at sum_law
    linarith
  · rw [max_eq_left h] at sum_law
    linarith

theorem short_segment_cost (r e s a b jump : ℝ) :
    s*(r-e)+r/2*((a-s)+(b-s+jump/2)) =
        r/2*(a+b)-e*s+r/4*jump := by ring

theorem forced_jump (r e h j : ℝ) (hr : 0 < r) (hh : 0 < h)
    (failure : 0 ≤ -e*(2*h)+r/4*j) : 8*e/r ≤ j/h := by
  rw [div_le_div_iff₀ hr hh]
  nlinarith

/-- Number of terms whose integer difference agrees, on binary inputs. -/
theorem six_patterns :
    (∑ i ∈ Finset.range 2, ∑ j ∈ Finset.range 2, ∑ k ∈ Finset.range 2,
      ∑ l ∈ Finset.range 2, if i+l = j+k then (1:ℕ) else 0) = 6 := by
  decide

theorem two_bits :
    4*(2:ℕ)^2 + 4*5^2 + 8^2 = 180 ∧ 180 * 36 = 5 * (6:ℕ)^4 := by
  decide

theorem uniform_strict :
    (8:ℕ)^70 > 2^99*3^70 ∧ Real.sqrt 2 < 99/70 := by
  constructor
  · decide
  · apply (Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ)≤99/70)).2
    norm_num

set_option exponentiation.threshold 15000
set_option maxRecDepth 20000
/-- The ten-bit total and the weaker lower comparison 2.859.
    The squared difference counts themselves are computed in collision.py. -/
theorem ten_bit_constants :
    12*264 + 180*103 + 180*223 + 140*234 + 12*442 = (99912:ℕ) ∧
    (99912:ℕ)^4000 > 2^14295 * 4954055658254640^1000 := by
  decide

end Orchard
