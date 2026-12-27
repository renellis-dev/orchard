import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
Local integer equations in note M, §4 and note O, §3. D indexes
digits, I the old readers except one, J the added readers. There is
no assumption about the number of digits or readers.
-/
open Finset
namespace Orchard.Sharing

variable {D I J : Type*} [Fintype D] [Fintype I] [Fintype J]

def linear (h v : D → ℤ) (f : I → D → ℤ) (g : J → D → ℤ) (d : D) : ℤ :=
  (∑ j, (g j d - h d)) - ∑ i, (f i d - v d)

def newTest (h v : D → ℤ) (f : I → D → ℤ) (g : J → D → ℤ) (d : D) : ℤ :=
  ∑ j, (g j d ^ 2 - h d ^ 2) - 2*h d*∑ i, (f i d - v d)

def oldTest (v : D → ℤ) (f : I → D → ℤ) (d : D) : ℤ :=
  ∑ i, (f i d ^ 2 - v d ^ 2)

omit [Fintype D] in
lemma new_diff (h v : D → ℤ) (f : I → D → ℤ) (g : J → D → ℤ) (d : D)
    (hc : linear h v f g d = 0) :
    newTest h v f g d = ∑ j, (g j d - h d)^2 := by
  unfold linear at hc
  unfold newTest
  rw [← sub_eq_zero.mp hc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

omit [Fintype D] [Fintype J] in
lemma old_diff (v : D → ℤ) (f : I → D → ℤ) (d : D)
    (hc : ∑ i, (f i d - v d) = 0) :
    oldTest v f d = ∑ i, (f i d - v d)^2 := by
  unfold oldTest
  have hz : 2*v d*∑ i, (f i d - v d)=0 := by rw [hc,mul_zero]
  rw [← sub_zero (∑ i, (f i d ^ 2 - v d ^ 2)),← hz,
      Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma square_filter (h : D → ℤ) (g : J → D → ℤ) :
    (∑ d, ∑ j, (g j d - h d)^2) = 0 ↔ ∀ j, g j=h := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg
    (fun _ _ => sq_nonneg _))]
  constructor
  · intro H j
    funext d
    have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      sq_nonneg (g i d-h d))).mp (H d (mem_univ _)) j (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp h₁)
  · intro H d _
    exact Finset.sum_eq_zero (fun j _ => by simp [H j])

theorem sharing_iff (h v : D → ℤ) (f : I → D → ℤ) (g : J → D → ℤ) :
    ((∀ d, linear h v f g d=0) ∧
     (∑ d, newTest h v f g d)=0 ∧ (∑ d, oldTest v f d)=0) ↔
       ((∀ j, g j=h) ∧ (∀ i, f i=v)) := by
  constructor
  · rintro ⟨hc,he,hf⟩
    have hn : ∀ j, g j=h := by
      apply (square_filter _ _).mp
      rw [← he]
      exact Finset.sum_congr rfl (fun d _ => (new_diff _ _ _ _ _ (hc d)).symm)
    have hz (d : D) : ∑ i, (f i d - v d) = 0 := by
      have h' := hc d
      unfold linear at h'
      rw [← sub_eq_zero.mp h']
      exact Finset.sum_eq_zero (fun j _ => by simp [hn j])
    refine ⟨hn,(square_filter v f).mp ?_⟩
    rw [← hf]
    exact Finset.sum_congr rfl (fun d _ => (old_diff _ _ _ (hz d)).symm)
  · rintro ⟨hn,ho⟩
    simp [linear,newTest,oldTest,hn,ho]

/-- Expansion of one negative tensor product in note P. The eᵢ
are entries of the all-ones matrices. -/
theorem offset (a b c : ℤ) :
    -(a*b*c) = (1-a)+a*(1-b)+a*b*(1-c)-1 := by ring
end Orchard.Sharing
