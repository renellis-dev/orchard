import Mathlib.Algebra.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/- Two exact finite steps in note I. The roots can be listed in any order,
so the exponents of a Laurent polynomial can start at a negative value.
No assertion concerning rounding or the asymptotic limit is made here. -/
noncomputable section
open Finset
namespace Orchard.Height

variable {N : ℕ} (z : Fin N → ℂ)

lemma orthogonal (hn : 0 < N) (hz : ∀ i, z i ^ N = 1)
    (hi : Function.Injective z) (r s : Fin N) :
    (∑ a ∈ range N, (z s / z r)^a) = if r=s then (N:ℂ) else 0 := by
  have hr : z r ≠ 0 := fun h => by
    have he := hz r
    rw [h,zero_pow (ne_of_gt hn)] at he
    exact zero_ne_one he
  by_cases h : r=s
  · subst s
    simp [div_self hr]
  · rw [if_neg h, geom_sum_eq (fun he => h (hi ((div_eq_one_iff_eq hr).mp he).symm)),
           div_pow,hz,hz]
    simp

/-- Exact inversion of any weighted coefficient window. For (6) take
z_r = omega^r and w_r = 2^r on the retained interval, zero elsewhere. -/
theorem coefficient_window (hn : 0 < N) (hz : ∀ i, z i ^ N = 1)
    (hi : Function.Injective z) (w u : Fin N → ℂ) :
    (∑ a ∈ range N, (∑ r, w r * (z r)⁻¹^a) * (∑ s, u s * (z s)^a)) =
    (N:ℂ) * ∑ r, w r * u r := by
  calc
    _ = ∑ a ∈ range N, ∑ r, ∑ s, (w r * u s) * (z s/z r)^a := by
      apply sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro r _
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro s _
      rw [div_eq_mul_inv, mul_pow]
      ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, orthogonal z hn hz hi, mul_ite, mul_zero]
      rw [Fintype.sum_ite_eq]
      ring

/-- Equality of an average on a sphere gives the constant tuple. -/
theorem sphere {A B : Type} [Fintype A] [Fintype B]
    (x : A → B → ℚ) (y : B → ℚ)
    (havg : ∀ j, ∑ i, x i j = (Fintype.card A:ℚ) * y j)
    (heq : ∀ i, ∑ j, x i j ^ 2 = ∑ j, y j ^ 2) : ∀ i j, x i j = y j := by
  have cross : (∑ i, ∑ j, x i j * y j) =
      (Fintype.card A:ℚ) * ∑ j, y j ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, havg]
    ring
  have h : (∑ i, ∑ j, (x i j - y j)^2) = 0 := by
    simp_rw [sub_sq, mul_assoc (2:ℚ) (x _ _), Finset.sum_add_distrib,
             Finset.sum_sub_distrib, ← Finset.mul_sum, heq, cross]
    simp only [sum_const,card_univ,nsmul_eq_mul]
    ring
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg (x i j-y j)))).mp h
  intro i j
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (x i j-y j))).mp (h1 i (mem_univ _)) j (mem_univ _)
  nlinarith [sq_nonneg (x i j-y j)]

/-- In a packed product the terms of shift zero are exactly the intended ones. -/
theorem constant_tuples {A B : Type} [Fintype A] [Fintype B] [Nonempty B] [DecidableEq B]
    (shift : (B → A) → ℤ)
    (hshift : ∀ f, shift f = 0 ↔ ∃ a, f = fun _ => a) (v : (B → A) → ℚ) :
    (∑ f, if shift f = 0 then v f else 0) = ∑ a, v (fun _ => a) := by
  classical
  symm
  apply Fintype.sum_of_injective (fun a : A => fun _ : B => a)
  · intro a b h
    exact congrFun h (Classical.arbitrary B)
  · intro f hf
    rw [if_neg]
    rintro e
    obtain ⟨a,h⟩ := (hshift f).mp e
    exact hf ⟨a,h.symm⟩
  · intro a
    rw [if_pos ((hshift _).mpr ⟨a,rfl⟩)]

end Orchard.Height
