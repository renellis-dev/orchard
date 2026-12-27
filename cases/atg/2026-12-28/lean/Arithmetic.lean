import Cube
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring
/-! Exact two-error cancellation after contraction with integer rows.
Both strict thresholds are hypotheses, independently of the numerator
and denominator heights of the intermediate dyadic maps. -/
namespace Orchard
open Finset

theorem cutoff {x z m : ℤ}
    (ht : |x| < m) (hr : |((x:ℚ) - (m:ℚ)*(z:ℚ))| < 1) : x = 0 := by
  have h : |x-m*z| < (1:ℤ) := by exact_mod_cast hr
  have hh := abs_lt.mp h
  have ha := abs_lt.mp ht
  have he : x = m*z := by omega
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨z,he⟩ (by omega)

variable {ι : Type*} [Fintype ι]

theorem bounded_sum (w v : ι → ℚ) {B C : ℚ}
    (hw : ∀ i, |w i| ≤ B) (hv : ∀ i, |v i| ≤ C) (hB : 0 ≤ B) :
    |∑ i, w i * v i| ≤ (Fintype.card ι : ℚ) * (B*C) := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [← Finset.card_univ,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  rw [abs_mul]
  exact mul_le_mul (hw i) (hv i) (abs_nonneg _) hB

theorem annihilate (x z w : ι → ℤ) (P L : ι → ℚ) (m : ℤ)
    (he : ∀ i, (x i : ℚ) = P i + (m:ℚ)*(z i:ℚ) + L i)
    (ha : (∑ i, (w i:ℚ)*P i) = 0)
    {B C E : ℚ} (hB : 0 ≤ B)
    (hw : ∀ i, |(w i:ℚ)| ≤ B) (hx : ∀ i, |(x i:ℚ)| ≤ C) (hL : ∀ i, |L i| ≤ E)
    (ht : (Fintype.card ι:ℚ)*(B*C) < m)
    (hl : (Fintype.card ι:ℚ)*(B*E) < 1) :
    ∑ i, w i*x i = (0:ℤ) := by
  have hx' := lt_of_le_of_lt (bounded_sum (fun i => (w i:ℚ))
    (fun i => (x i:ℚ)) hw hx hB) ht
  have hl' := lt_of_le_of_lt (bounded_sum (fun i => (w i:ℚ)) L hw hL hB) hl
  apply cutoff (z := ∑ i, w i*z i) (m := m)
  · have hs : |((∑ i, w i*x i : ℤ) : ℚ)| < (m:ℚ) := by
      simp only [Int.cast_sum,Int.cast_mul]; exact hx'
    exact_mod_cast hs
  · have h : ((∑ i, w i*x i : ℤ) : ℚ) - (m:ℚ)*((∑ i,w i*z i : ℤ) : ℚ)
        = (∑ i, (w i:ℚ)*P i) + ∑ i, (w i:ℚ)*L i := by
      simp only [Int.cast_sum, Int.cast_mul, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [he]
      ring
    rw [h,ha,zero_add]
    exact hl'

/-- A collision of subset sums has the same entry bound as a single sum
of all absolute values, with no factor of two. -/
theorem difference_height (s t : Finset ι) (v : ι → ℤ) {H : ℤ}
    (hH : 0 ≤ H) (hv : ∀ i, |v i| ≤ H) :
    |(∑ i ∈ s,v i) - (∑ i ∈ t,v i)| ≤ Fintype.card ι * H := by
  classical
  have hc (u : Finset ι) :
      (∑ i, if i ∈ u then v i else 0) = ∑ i ∈ u, v i := by
    rw [← Finset.sum_filter]; simp
  rw [← hc s, ← hc t, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [← Finset.card_univ, ← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;>
    simp [hi,hj,hv i,hH]

end Orchard
