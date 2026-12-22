import Planes
import Bias

namespace Orchard
open Finset LinearMap Module

theorem one_negative {I : Type*} [Fintype I] (num : Fintype.card I = 18)
    (bit : I → F) (val : (∑ i, if bit i = 0 then (1:ℤ) else -1) = 16) :
    ∃ j, bit j = 1 ∧ ∀ k, k ≠ j → bit k = 0 := by
  let s := fun i => if bit i ≠ 0 then (1:ℤ) else -1
  have h : IsSign s := by intro i; simp only [s]; split <;> simp
  have e : ∑ i, s i = -16 := by
    rw [← val, ← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    by_cases u : bit i = 0 <;> simp [s,u]
  rw [signed_count s h, num] at e
  have card : #{x | s x = 1} = 1 := by omega
  obtain ⟨j,hj⟩ := card_eq_one.mp card
  have single (k : I) : bit k ≠ 0 ↔ k = j := by
    classical
    have h' : k ∈ univ.filter (fun i => s i = 1) ↔ k ∈ ({j} : Finset I) := by rw [hj]
    simpa [s] using h'
  refine ⟨j,?_, fun k hk => by_contra fun hn => hk ((single k).mp hn)⟩
  have z : ∀ v : F, v = 0 ∨ v = 1 := by decide
  exact (z _).resolve_left ((single j).mpr rfl)

/-- A signed restriction with all 18 row sums equal to 16 would yield
    18 linearly independent vectors in the 8+2 dimensional lifted space. -/
theorem no_eighteen {I V : Type*} [Fintype I] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (num : Fintype.card I = 18) (dim : finrank F V = 8)
    (B : LinearMap.BilinForm F V) (sym : B.IsSymm) (p : I → V) (r : I → F)
    (rows : ∀ i, ∑ j, (if B (p i) (p j) + r i + r j = 0 then (1:ℤ) else -1) = 16) :
    False := by
  classical
  let bit := fun i j => B (p i) (p j) + r i + r j
  have bs : ∀ i j, bit i j = bit j i := by
    intro i j
    unfold bit
    rw [sym.eq (p i) (p j), add_right_comm]
  have h : ∀ i, ∃ j, bit i j = 1 ∧ ∀ k, k ≠ j → bit i k = 0 :=
    fun i => one_negative num _ (rows i)
  let v := fun i => (p i, (1:F), r i)
  let ell : I → (V × F × F →ₗ[F] F) := fun i =>
    (B (p i)).coprod ((r i • LinearMap.id).coprod LinearMap.id)
  have ev : ∀ i j, ell i (v j) = bit i j := by
    intro i j
    simp [ell,v,bit,add_assoc]
  have li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨j, hj, _⟩ := h i
    obtain ⟨k, _, hrest⟩ := h j
    have hit : bit j i = 1 := (bs j i).trans hj
    have e : i = k := by
      by_contra ne
      have contra := hrest i ne
      rw [hit] at contra
      exact one_ne_zero contra
    subst k
    have lhs := congrArg (ell j) hg
    rw [map_sum, map_zero, sum_eq_single i] at lhs
    · simpa [map_smul,ev,hit] using lhs
    · intro z _ ne
      simp [map_smul, ev, hrest z ne]
    · simp
  have hdim := li.fintype_card_le_finrank
  rw [num, finrank_prod, finrank_prod, finrank_self, dim] at hdim
  omega
end Orchard
