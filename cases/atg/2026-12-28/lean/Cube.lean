import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
open Module Submodule Finset
open scoped BigOperators
noncomputable section

/-!
An algebraic version of the short-rows lemma.  A "colour" may be the
list of integer pairings.  We take all collisions, rather than a single
large fibre.  In the quotient by their span, subset sums of a basis
must have pairwise distinct colours.  This is equivalent for the bound
used in the manuscript and does not require any choice of pivots.
-/
namespace Orchard

variable {ι V Ω : Type*} [AddCommGroup V] [Module ℚ V]

def collisions (v : ι → V) (colour : Finset ι → Ω) : Set V :=
  {x | ∃ s t : Finset ι, colour s = colour t ∧ x = (∑ i ∈ s, v i) - ∑ i ∈ t, v i}

theorem binary_unique [Fintype ι] (v : ι → V) (hv : LinearIndependent ℚ v)
    {s t : Finset ι} (he : (∑ i ∈ s, v i) = ∑ i ∈ t, v i) : s = t := by
  classical
  let c : Finset ι → ι → ℚ := fun u i => if i ∈ u then 1 else 0
  have hc (u : Finset ι) : (∑ i, c u i • v i) = ∑ i ∈ u, v i := by
    calc
      _ = ∑ i, (if i ∈ u then v i else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : i ∈ u <;> simp [c,h]
      _ = _ := by rw [← Finset.sum_filter]; simp
  have hz : (∑ i, (c s i - c t i) • v i) = 0 := by
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, hc, hc, he, sub_self]
  have hf := (Fintype.linearIndependent_iff.mp hv) _ hz
  ext i
  have e := sub_eq_zero.mp (hf i)
  by_cases h : i ∈ s <;> by_cases k : i ∈ t <;> simp [c,h,k] at e ⊢

theorem collision_codim [Fintype ι] [Fintype Ω] [Module.Finite ℚ V]
    (v : ι → V) (hv : Submodule.span ℚ (Set.range v) = ⊤)
    (colour : Finset ι → Ω) (b : ℕ) (hb : Fintype.card Ω ≤ 2 ^ b) :
    finrank ℚ V ≤ b + finrank ℚ (Submodule.span ℚ (collisions v colour)) := by
  classical
  let W := Submodule.span ℚ (collisions v colour)
  let u : ι → V ⧸ W := W.mkQ ∘ v
  have htop : Submodule.span ℚ (Set.range u) = ⊤ := by
    rw [show Set.range u = W.mkQ '' Set.range v from Set.range_comp _ _,
      ← Submodule.map_span, hv, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr W.mkQ_surjective
  obtain ⟨κ, a, ha, hspan, hind⟩ := exists_linearIndependent' ℚ u
  letI : Fintype κ := Fintype.ofInjective a ha
  have hcard : finrank ℚ (V ⧸ W) = Fintype.card κ := by
    have h := finrank_span_eq_card hind
    rw [hspan, htop, finrank_top] at h
    exact h
  let code : Finset κ → Ω := fun s => colour (s.image a)
  have hinj : Function.Injective code := by
    intro s t hst
    have hc : (∑ i ∈ s.image a, v i) - (∑ i ∈ t.image a, v i) ∈ W :=
      Submodule.subset_span (show _ ∈ collisions v colour from
        ⟨s.image a,t.image a,hst,rfl⟩)
    have he : W.mkQ (∑ i ∈ s.image a, v i) = W.mkQ (∑ i ∈ t.image a, v i) :=
      (Submodule.Quotient.eq W).mpr hc
    rw [Finset.sum_image ha.injOn, Finset.sum_image ha.injOn, map_sum, map_sum] at he
    exact binary_unique (u ∘ a) hind he
  have hpow := (Fintype.card_le_of_injective code hinj).trans hb
  rw [Fintype.card_finset] at hpow
  have hk := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp hpow
  change finrank ℚ V ≤ b + finrank ℚ W
  rw [← W.finrank_quotient_add_finrank, hcard]
  exact Nat.add_le_add_right hk _

theorem collision_annihilated {W : Type*} [AddCommGroup W] [Module ℚ W]
    (v : ι → V) (colour : Finset ι → Ω) (P : V →ₗ[ℚ] W)
    (hc : ∀ s t : Finset ι, colour s = colour t →
      P (∑ i ∈ s, v i) = P (∑ i ∈ t, v i)) :
    Submodule.span ℚ (collisions v colour) ≤ LinearMap.ker P := by
  apply Submodule.span_le.mpr
  rintro x ⟨s,t,he,rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hc s t he, sub_self]

end Orchard
