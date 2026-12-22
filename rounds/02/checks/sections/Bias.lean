import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

/-! Signed functions on a finite additive group. These lemmas work with
    integers, so the thresholds are exact even at equality. -/
namespace Orchard
open Finset
variable {A : Type*} [AddCommGroup A] [Fintype A]

def IsSign (s : A → ℤ) : Prop := ∀ x, s x = 1 ∨ s x = -1

def corr (s : A → ℤ) (h : A) : ℤ := ∑ x, s (x+h) * s x

theorem total_corr (s : A → ℤ) : ∑ h, corr s h = (∑ x, s x)^2 := by
  unfold corr
  rw [sum_comm, sq, sum_mul_sum]
  refine sum_congr rfl ?_
  intro x _
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ (by intro y; exact mul_comm _ _)

theorem cancel {f : A → ℤ} (a : A) (hx : ∀ x, f (x+a) = - f x) :
    ∑ x, f x = 0 := by
  have hh : (∑ x, f x) = -(∑ x, f x) := by
    rw [← sum_neg_distrib]
    symm
    exact Fintype.sum_equiv (Equiv.addRight a) _ _ (by intro x; exact (hx x).symm)
  omega

/-- A sign with a nontrivial second derivative in direction h
    has zero autocorrelation at h. Summing gives the bias bound. -/
theorem bias_sq (s : A → ℤ) (hs : IsSign s) (K : Finset A)
    (outside : ∀ h, h ∉ K → ∃ a, ∀ x, s (x+a+h) * s (x+a) = -(s (x+h) * s x)) :
    (∑ x, s x)^2 ≤ (Fintype.card A : ℤ) * K.card := by
  classical
  rw [← total_corr]
  calc
    _ ≤ ∑ h, (if h ∈ K then (Fintype.card A : ℤ) else 0) := by
      apply sum_le_sum
      intro h _
      split
      · unfold corr
        have m : ∑ _x : A, (1:ℤ) = (Fintype.card A : ℤ) := by simp
        rw [← m]
        apply sum_le_sum
        intro x _
        rcases hs (x+h) with hp|hp <;> rcases hs x with hx|hx <;> simp [hp,hx]
      · rename_i hK
        obtain ⟨a,ha⟩ := outside h hK
        exact (cancel (f := fun x => s (x+h)*s x) a ha).le
    _ = _ := by rw [sum_ite_mem]; simp [mul_comm]

omit [AddCommGroup A] in
theorem signed_count (s : A → ℤ) (hs : IsSign s) :
    ∑ x, s x = 2 * (#{x | s x = 1} : ℤ) - Fintype.card A := by
  have eqn : ∀ x, s x = 2 * (if s x = 1 then 1 else 0) - 1 := by
    intro x
    rcases hs x with h|h <;> simp [h]
  calc
    _ = ∑ x, (2 * (if s x = 1 then 1 else 0) - (1:ℤ)) :=
      sum_congr rfl fun x _ => eqn x
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, sum_boole]; simp

omit [AddCommGroup A] in
/-- Two quadratic constraints covering strictly more than half must
    pass the three-bias test. -/
theorem pair_rule (s t : A → ℤ) (hs : IsSign s) (ht : IsSign t)
    (common : Fintype.card A < 2 * #{x | s x = 1 ∧ t x = 1}) :
    (Fintype.card A : ℤ) < (∑ x, s x) + (∑ x, t x) + ∑ x, s x * t x := by
  have eqn : ∀ x, (1 : ℤ) + s x + t x + s x * t x =
      4 * (if s x = 1 ∧ t x = 1 then 1 else 0) := by
    intro x
    rcases hs x with h|h <;> rcases ht x with g|g <;> simp [h,g]
  have total := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun x _ => eqn x)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole] at total
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at total
  omega

/-- Constant signed differences are the affine case. -/
def IsAffineSign (s : A → ℤ) : Prop :=
  ∀ a, (∀ x, s (x+a) = s x) ∨ (∀ x, s (x+a) = -s x)

theorem affine_pos (s : A → ℤ) (hs : IsSign s) (ha : IsAffineSign s)
    (pos : 0 < ∑ x, s x) : ∀ x, s x = 1 := by
  have tr : ∀ a x, s (x+a) = s x := by
    intro a
    rcases ha a with e|e
    · exact e
    · exact absurd (cancel a e) (ne_of_gt pos)
  intro x
  rcases hs x with h|h
  · exact h
  · have many : ∀ y, s y = -1 := by
      intro y
      have u := tr (y-x) x
      rw [add_comm, sub_add_cancel] at u
      exact u.trans h
    have neg := sum_nonpos (s := univ) (f := s) (by
      intro y _
      rw [many]
      decide)
    exact absurd neg (not_le.mpr pos)

theorem affine_half (s : A → ℤ) (hs : IsSign s) (ha : IsAffineSign s)
    (many : Fintype.card A < 2 * #{x | s x = 1}) : ∀ x, s x = 1 := by
  apply affine_pos s hs ha
  rw [signed_count s hs]
  omega

/-- Quadratic signs have affine first differences. More than three
    quarters of positive values imply the sign is identically one. -/
theorem quadratic_three_quarters (s : A → ℤ) (hs : IsSign s)
    (hq : ∀ h, IsAffineSign (fun x => s (x+h) * s x))
    (many : 3 * Fintype.card A < 4 * #{x | s x = 1}) : ∀ x, s x = 1 := by
  apply affine_half s hs _ (by omega)
  intro h
  left
  have val : IsSign (fun x => s (x+h) * s x) := by
    intro x
    rcases hs (x+h) with f|f <;> rcases hs x with g|g <;> simp [f,g]
  have lower : ∑ x, (s (x+h) + s x - 1) ≤ corr s h := by
    apply sum_le_sum
    intro x _
    rcases hs (x+h) with f|f <;> rcases hs x with g|g <;> simp [f,g]
  have shift : ∑ x, s (x+h) = ∑ x, s x :=
    Fintype.sum_equiv (Equiv.addRight h) _ _ (by intro x; rfl)
  rw [sum_sub_distrib, sum_add_distrib, shift, signed_count s hs] at lower
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at lower
  have positive : 0 < corr s h := by omega
  intro x
  have e : s (x+h) * s x = 1 := affine_pos _ val (hq h) positive x
  rcases hs x with g|g <;> simp [g] at e ⊢ <;> omega

end Orchard
