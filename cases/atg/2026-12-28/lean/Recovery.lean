import Halving

open Module Submodule Finset
noncomputable section
namespace Orchard
variable {K V ι G : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem stack_inverse [Fintype ι] (U : ι → Submodule K V)
    (he : ∀ x : V, (∀ i, x ∈ U i) → x = 0) :
    ∃ A : ι → V →ₗ[K] V, (∑ i, A i) = LinearMap.id ∧
      ∀ i, U i ≤ LinearMap.ker (A i) := by
  classical
  let Q : ι → Type _ := fun i => V ⧸ U i
  let P : V →ₗ[K] (∀ i, Q i) := LinearMap.pi fun i => (U i).mkQ
  have hx : LinearMap.ker P = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro x h
    apply he
    intro i
    exact (Submodule.Quotient.mk_eq_zero (U i)).mp (congrFun h i)
  obtain ⟨B,hB⟩ := P.exists_leftInverse_of_injective hx
  let A : ι → V →ₗ[K] V := fun i =>
    B.comp ((LinearMap.single K Q i).comp (U i).mkQ)
  refine ⟨A,?_,?_⟩
  · ext x
    rw [LinearMap.sum_apply]
    change (∑ i, B (Pi.single i (P x i))) = x
    rw [← map_sum, Finset.univ_sum_single]
    exact LinearMap.congr_fun hB x
  · intro i x hx
    have h0 : (U i).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero (U i)).mpr hx
    rw [LinearMap.mem_ker]
    change B ((LinearMap.single K Q i) ((U i).mkQ x)) = 0
    rw [h0, map_zero, map_zero]

variable [FiniteDimensional K V] [Group G] [Fintype G]

theorem recover (ρ : G →* (V ≃ₗ[K] V)) (U : Submodule K V)
    (small : ∀ A : Submodule K V, (∀ g, act ρ g A = A) →
      A ≠ ⊥ → 2 * finrank K U ≤ finrank K A)
    (n : ℕ) (hn : finrank K V < 2^n) :
    ∃ s : Finset G, s.card ≤ n ∧
      ∃ A : s → V →ₗ[K] V, (∑ g, A g) = LinearMap.id ∧
        ∀ g : s, act ρ g.val U ≤ LinearMap.ker (A g) := by
  obtain ⟨s,hs,he⟩ := empty_intersection ρ U small n hn
  refine ⟨s,hs,stack_inverse (fun g : s => act ρ g.val U) ?_⟩
  intro x hx
  exact he x (fun g hg => hx ⟨g,hg⟩)

end Orchard
