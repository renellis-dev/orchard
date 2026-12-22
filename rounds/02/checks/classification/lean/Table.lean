import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Finite contingency tables. One vector d contains the diagonal counts.
   The nonnegative off-diagonal table q has zero diagonal. -/
namespace Orchard.Agreement
open Finset
variable {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

def out (q : ι → ι → 𝕜) (i : ι) : 𝕜 := ∑ j, q i j
def inc (q : ι → ι → 𝕜) (i : ι) : 𝕜 := ∑ j, q j i
def err (q : ι → ι → 𝕜) : 𝕜 := ∑ i, out q i
def mass (d : ι → 𝕜) : 𝕜 := ∑ i, d i
def dot (d : ι → 𝕜) (q : ι → ι → 𝕜) : 𝕜 :=
  ∑ i, (d i + out q i) * (d i + inc q i)
variable {q : ι → ι → 𝕜} {d : ι → 𝕜}

theorem mass_nonneg (h : ∀ i, 0 ≤ d i) : 0 ≤ mass d :=
  sum_nonneg fun i _ => h i
theorem out_nonneg (h : ∀ i j, 0 ≤ q i j) (i) : 0 ≤ out q i :=
  sum_nonneg fun j _ => h i j
theorem inc_nonneg (h : ∀ i j, 0 ≤ q i j) (i) : 0 ≤ inc q i :=
  sum_nonneg fun j _ => h j i
theorem err_nonneg (h : ∀ i j, 0 ≤ q i j) : 0 ≤ err q :=
  sum_nonneg fun i _ => out_nonneg h i
omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem total_in (q : ι → ι → 𝕜) : (∑ i, inc q i) = err q := by
  unfold err inc out
  exact sum_comm

theorem incident (h : ∀ i j, 0 ≤ q i j) (hz : ∀ i, q i i = 0) (i : ι) :
    out q i + inc q i ≤ err q := by
  classical
  rw [err, ← add_sum_erase _ _ (mem_univ i), inc, ← add_sum_erase _ _ (mem_univ i), hz, zero_add]
  apply add_le_add le_rfl
  exact sum_le_sum fun j _ => single_le_sum (f := fun t => q j t) (fun t _ => h j t) (mem_univ i)

/-- The upper endpoint for the chance numerator. -/
theorem dot_upper (hd : ∀ i, 0 ≤ d i) (h : ∀ i j, 0 ≤ q i j)
    (hz : ∀ i, q i i = 0) :
    2 * dot d q ≤ (mass d + err q)^2 + (mass d)^2 := by
  classical
  have hp (i : ι) :
      4 * ((d i + out q i) * (d i + inc q i))
        ≤ 4 * (mass d + err q) * d i + err q * (out q i + inc q i) := by
    have d0 := hd i
    have d1 : d i ≤ mass d := single_le_sum (f := d) (fun a _ => hd a) (mem_univ i)
    have v := incident h hz i
    have wn := add_nonneg (out_nonneg h i) (inc_nonneg h i)
    nlinarith only [mul_le_mul_of_nonneg_left d1 d0, mul_le_mul_of_nonneg_left v d0,
      mul_le_mul_of_nonneg_right v wn, sq_nonneg (out q i - inc q i)]
  have H := sum_le_sum (s := univ) (fun i _ => hp i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib, total_in] at H
  change 4 * dot d q ≤ 4 * (mass d + err q) * mass d + err q * (err q + err q) at H
  linarith

/-- The error-edge contribution to the chance numerator. -/
theorem dot_edge (d : ι → 𝕜) (h : ∀ i j, 0 ≤ q i j) :
    (∑ i, d i ^ 2) + ∑ i, ∑ j, q i j * (d i + d j) ≤ dot d q := by
  have H : (∑ i, ∑ j, q i j * (d i + d j)) =
      ∑ i, (out q i * d i + inc q i * d i) := by
    simp_rw [out, inc, mul_add, sum_add_distrib, sum_mul]
    exact congrArg (_ + ·) sum_comm
  rw [H, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  nlinarith only [mul_nonneg (out_nonneg h i) (inc_nonneg h i)]

/-- Each off-diagonal observation must pay for two distinct endpoints. -/
theorem edge_dual {L A B : 𝕜}
    (base : ∀ i, L*d i - B ≤ d i ^ 2)
    (extra : ∀ i, (L-err q)*d i - A ≤ d i ^ 2)
    {u v : ι} (huv : u ≠ v) :
    L * mass d - 2*A - ((Fintype.card ι : 𝕜)-2)*B ≤
      (∑ i, d i ^ 2) + err q * (d u + d v) := by
  classical
  let f (i : ι) := d i ^ 2 - (L*d i - B)
  have sumf : (∑ i, f i) = (∑ i, d i^2) - (L*mass d - (Fintype.card ι : 𝕜)*B) := by
    simp only [f, mass, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have h2 : f u + f v ≤ ∑ i, f i := by
    rw [← add_sum_erase _ _ (mem_univ u)]
    exact add_le_add le_rfl (single_le_sum (f := f) (fun i _ => sub_nonneg.mpr (base i))
      (mem_erase.mpr ⟨Ne.symm huv,mem_univ v⟩))
  rw [sumf] at h2
  unfold f at h2
  linarith only [h2, extra u, extra v]
/-- Lower bounds proved against every pair control every error table. -/
theorem dot_local [Nontrivial ι] {Z : 𝕜}
    (h : ∀ i j, 0 ≤ q i j) (hz : ∀ i, q i i = 0)
    (localbound : ∀ {u v : ι}, u ≠ v →
      Z ≤ (∑ i, d i ^ 2) + err q * (d u + d v)) : Z ≤ dot d q := by
  refine le_trans ?_ (dot_edge d h)
  by_cases zero : err q = 0
  · obtain ⟨u,v,ne⟩ := exists_pair_ne ι
    have t := localbound ne
    rw [zero,zero_mul,add_zero] at t
    have vanishes (i j : ι) : q i j = 0 := by
      have a : q i j ≤ out q i :=
        single_le_sum (f := q i) (fun j _ => h i j) (mem_univ j)
      have b : out q i ≤ err q :=
        single_le_sum (f := out q) (fun i _ => out_nonneg h i) (mem_univ i)
      exact le_antisymm ((a.trans b).trans zero.le) (h i j)
    simp only [vanishes,zero_mul,sum_const_zero,add_zero]
    exact t
  · let z := Z - (∑ i, d i ^ 2)
    have p (i j : ι) : q i j * z ≤ err q * (q i j * (d i + d j)) := by
      by_cases he : i=j
      · subst j
        simp [hz]
      · have hp : z ≤ err q * (d i + d j) := by
          unfold z
          linarith only [localbound he]
        exact (mul_le_mul_of_nonneg_left hp (h i j)).trans_eq (by ring)
    have H := sum_le_sum (s:=univ) (fun i _ =>
      sum_le_sum (s:=univ) (fun j _ => p i j))
    simp only [← sum_mul,← mul_sum] at H
    have H' : err q * z ≤ err q * (∑ i, ∑ j, q i j * (d i + d j)) := H
    have t := le_of_mul_le_mul_left H' (lt_of_le_of_ne (err_nonneg h) (Ne.symm zero))
    unfold z at t
    linarith only [t]

/-- A two-price certificate, valid even if some labels are unused. -/
theorem dot_dual [Nontrivial ι] {L A B : 𝕜}
    (h : ∀ i j, 0 ≤ q i j) (hz : ∀ i, q i i = 0)
    (base : ∀ i, L*d i - B ≤ d i ^ 2)
    (extra : ∀ i, (L-err q)*d i - A ≤ d i ^ 2) :
    L * mass d - 2*A - ((Fintype.card ι : 𝕜)-2)*B ≤ dot d q := by
  exact dot_local h hz (fun ne => edge_dual base extra ne)

end Orchard.Agreement
