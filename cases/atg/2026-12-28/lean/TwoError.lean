import Action

/- Combination of the arithmetic lower bound and the product-action argument.
A representation is supplied with two explicit properties: it permutes
coordinate axes transitively and can separate any two by a diagonal sign. -/
open Module Submodule Finset
noncomputable section
namespace Orchard.Cover
variable {ι G : Type*} [Fintype ι] [DecidableEq ι] [Group G]
abbrev Coord (ι : Type*) := ι → ℚ

def moves (ρ : G →* (Coord ι ≃ₗ[ℚ] Coord ι)) : Prop :=
  ∀ i j : ι, ∃ g : G, ρ g (Pi.single i 1) = Pi.single j 1

def signs (ρ : G →* (Coord ι ≃ₗ[ℚ] Coord ι)) : Prop :=
  ∀ i j : ι, i ≠ j → ∃ g : G, ∀ v : Coord ι,
    (ρ g v) i = v i ∧ (ρ g v) j = -v j ∧ (∀ h, v h = 0 → (ρ g v) h = 0)

theorem separate (ρ : G →* (Coord ι ≃ₗ[ℚ] Coord ι)) (hd : signs ρ)
    (W : Submodule ℚ (Coord ι)) (hw : ∀ g, act ρ g W = W)
    (v : Coord ι) (hv : v ∈ W) (i : ι) (hi : v i ≠ 0) :
    (Pi.single i 1 : Coord ι) ∈ W := by
  classical
  have aux (S : Finset ι) (hs : i ∉ S) :
      ∃ w : Coord ι, w ∈ W ∧ w i ≠ 0 ∧ ∀ k ∈ S, w k = 0 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨v,hv,hi,by simp⟩
    | @insert j S _ ih =>
      have hij : i ≠ j := fun h => hs (Finset.mem_insert.mpr (.inl h))
      obtain ⟨w,hw',hn,hz⟩ := ih (fun h => hs (Finset.mem_insert.mpr (.inr h)))
      obtain ⟨g,hg⟩ := hd i j hij
      obtain ⟨h1,h2,h3⟩ := hg w
      have hm : ρ g w ∈ W := by
        rw [← hw g]
        exact ⟨w,hw',rfl⟩
      refine ⟨w + ρ g w,W.add_mem hw' hm,?_,?_⟩
      · rw [Pi.add_apply,h1,← two_mul]
        exact mul_ne_zero (by norm_num) hn
      · intro k hk
        rw [Pi.add_apply]
        rcases Finset.mem_insert.mp hk with h|h
        · rw [h,h2,add_neg_cancel]
        · rw [hz k h,h3 k (hz k h),add_zero]
  obtain ⟨w,hw',hn,hz⟩ := aux (Finset.univ.erase i) (by simp)
  have h : (w i)⁻¹ • w = (Pi.single i 1 : Coord ι) := by
    funext j
    by_cases h : j=i
    · subst j
      simp [hn]
    · have hj := hz j (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
      simp [h,hj]
  rw [← h]
  exact W.smul_mem _ hw'

theorem irreducible (ρ : G →* (Coord ι ≃ₗ[ℚ] Coord ι)) (hm : moves ρ) (hd : signs ρ)
    (W : Submodule ℚ (Coord ι)) (hw : ∀ g, act ρ g W = W) (hne : W ≠ ⊥) : W = ⊤ := by
  classical
  obtain ⟨v,hv,hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv0 (funext h)
  have hsing := separate ρ hd W hw v hv i hi
  apply top_unique
  intro w _
  have hsum : (∑ j, Pi.single j (w j)) ∈ W := by
    apply Submodule.sum_mem
    intro j _
    obtain ⟨g,hg⟩ := hm i j
    have hj : (Pi.single j 1 : Coord ι) ∈ W := by
      rw [← hw g]
      exact ⟨Pi.single i 1,hsing,hg⟩
    have hh : w j • (Pi.single j 1 : Coord ι) = Pi.single j (w j) := by
      funext k
      by_cases hk : k=j
      · subst k
        simp
      · simp [hk]
    rw [← hh]
    exact W.smul_mem _ hj
  rwa [Finset.univ_sum_single] at hsum

def columnMap (Q : ι → ι → ℤ) : Coord ι →ₗ[ℚ] Coord ι :=
  ∑ i, (LinearMap.proj i).smulRight (asColumn Q i)

theorem span_in_range (Q : ι → ι → ℤ) :
    Submodule.span ℚ (Set.range (asColumn Q)) ≤ LinearMap.range (columnMap Q) := by
  classical
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  refine ⟨Pi.single j 1,?_⟩
  unfold columnMap
  rw [LinearMap.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [h]
  · simp

variable [Fintype G]
theorem two_error_recovery {a B c n : ℕ}
    (ρ : G →* (Coord ι ≃ₗ[ℚ] Coord ι)) (hm : moves ρ) (hs : signs ρ)
    (Q Z : ι → ι → ℤ) (L : ι → ι → ℚ) (d : ℚ)
    (hn : 0 < n) (hc : a+1 ≤ c)
    (hN : Fintype.card ι ≤ 2^(a*n))
    (hid : ∀ i j, (if i=j then (1:ℚ) else 0) =
           (Q i j:ℚ)/d + (2:ℚ)^(c*n)*(Z i j:ℚ) + L i j)
    (he : ∀ i j, |L i j| ≤ 1/(2:ℚ)^(c*n))
    (hq : ∀ i j, |Q i j| ≤ (2:ℤ)^(B*n)) :
    ∃ s : Finset G, s.card ≤ (a*n+1)*(a+B+3) ∧ ∃ A : s → Coord ι →ₗ[ℚ] Coord ι,
      (∑ g : s, (A g).comp ((columnMap Q).comp (ρ g.val).symm.toLinearMap)) =
        LinearMap.id := by
  have hr := Orchard.identity_fraction Q Z L d hn hc hN hid he hq
  have hd : finrank ℚ (Coord ι) = Fintype.card ι := Module.finrank_pi ℚ
  apply matrix_recovery (a+B+3) ρ (by omega) (irreducible ρ hm hs) (columnMap Q)
  · rw [hd]
    exact hr.trans (Nat.mul_le_mul_left _ (Submodule.finrank_mono (span_in_range Q)))
  · rw [hd,pow_succ]
    have hpow : 0 < (2:ℕ)^(a*n) := by positivity
    omega

end Orchard.Cover
