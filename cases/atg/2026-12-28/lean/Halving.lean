import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
A field-independent substitute for averaging orthogonal projections.
On a representation with no small nonzero invariant subspace, some
translate of a sufficiently small subspace at least halves any intersection.
-/
open Module Submodule Finset
noncomputable section
namespace Orchard

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group G] [Fintype G]

abbrev act (ρ : G →* (V ≃ₗ[K] V)) (g : G) (U : Submodule K V) : Submodule K V :=
  U.map (ρ g).toLinearMap

omit [FiniteDimensional K V] [Fintype G] in
lemma act_rank (ρ : G →* (V ≃ₗ[K] V)) (g : G) (U : Submodule K V) :
    finrank K (act ρ g U) = finrank K U :=
  (ρ g).finrank_map_eq U

omit [FiniteDimensional K V] [Fintype G] in
lemma act_mul (ρ : G →* (V ≃ₗ[K] V)) (g h : G) (U : Submodule K V) :
    act ρ (g * h) U = act ρ g (act ρ h U) := by
  unfold act
  rw [← Submodule.map_comp, map_mul]
  rfl

def excess (W A : Submodule K V) : ℤ :=
  2 * (finrank K ↥(A ⊓ W : Submodule K V) : ℤ) - (finrank K A : ℤ)

lemma excess_sup_inf (W A B : Submodule K V) :
    excess W A + excess W B ≤ excess W (A ⊔ B) + excess W (A ⊓ B) := by
  have h : (A ⊓ W) ⊔ (B ⊓ W) ≤ (A ⊔ B) ⊓ W :=
    sup_le (inf_le_inf_right W le_sup_left) (inf_le_inf_right W le_sup_right)
  have hdim := Submodule.finrank_mono h
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ W) (B ⊓ W)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [show (A ⊓ W) ⊓ (B ⊓ W) = (A ⊓ B) ⊓ W by
    simp only [inf_assoc,inf_left_comm,inf_comm,inf_idem]
    rw [← inf_assoc,inf_idem]] at h1
  unfold excess
  omega

variable (ρ : G →* (V ≃ₗ[K] V)) (U : Submodule K V)

def score (A : Submodule K V) : ℤ := ∑ g : G, excess (act ρ g U) A

lemma score_sup_inf (A B : Submodule K V) :
    score ρ U A + score ρ U B ≤ score ρ U (A ⊔ B) + score ρ U (A ⊓ B) := by
  unfold score
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => excess_sup_inf _ A B

omit [FiniteDimensional K V] in
lemma score_act (g : G) (A : Submodule K V) :
    score ρ U (act ρ g A) = score ρ U A := by
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  change excess (act ρ h U) A = excess (act ρ (g*h) U) (act ρ g A)
  rw [act_mul]
  have hi : act ρ g A ⊓ act ρ g (act ρ h U) = act ρ g (A ⊓ act ρ h U) :=
    (Submodule.map_inf (ρ g).toLinearMap (ρ g).injective).symm
  unfold excess
  rw [hi, act_rank, act_rank]

lemma invariant_max :
    ∃ A : Submodule K V, (∀ g, act ρ g A = A) ∧
        ∀ B : Submodule K V, score ρ U B ≤ score ρ U A := by
  let P : ℤ → Prop := fun z => ∃ B : Submodule K V, score ρ U B = z
  have hbd : ∃ b : ℤ, ∀ z : ℤ, P z → z ≤ b := by
    refine ⟨∑ _g : G, 2 * (finrank K V : ℤ), ?_⟩
    rintro _ ⟨B,rfl⟩
    apply sum_le_sum
    intro g _
    have hh := Submodule.finrank_le (B ⊓ act ρ g U)
    unfold excess
    omega
  obtain ⟨c, ⟨B,hB⟩, hmax⟩ :=
    Int.exists_greatest_of_bdd (P := P) hbd ⟨_,⊥,rfl⟩
  have hc (S : Submodule K V) : score ρ U S ≤ c := hmax _ ⟨S,rfl⟩
  let Q : ℤ → Prop := fun z => ∃ A : Submodule K V, score ρ U A = c ∧
    (finrank K A : ℤ) = z
  have hbd' : ∃ b : ℤ, ∀ z : ℤ, Q z → z ≤ b := by
    refine ⟨finrank K V, ?_⟩
    rintro _ ⟨A,-,rfl⟩
    exact_mod_cast A.finrank_le
  obtain ⟨m,⟨A,hA,hm⟩,hMax⟩ :=
    Int.exists_greatest_of_bdd (P := Q) hbd' ⟨_,B,hB,rfl⟩
  refine ⟨A,?_,fun S => (hc S).trans (le_of_eq hA.symm)⟩
  intro g
  have hle := score_sup_inf ρ U A (act ρ g A)
  rw [score_act, hA] at hle
  have hx : score ρ U (A ⊔ act ρ g A) = c := by
    have := hc (A ⊓ act ρ g A)
    have := hc (A ⊔ act ρ g A)
    omega
  have he := hMax _ ⟨A ⊔ act ρ g A,hx,rfl⟩
  have hm' : finrank K ↥(A ⊔ act ρ g A) ≤ finrank K A := by omega
  have hf := Submodule.eq_of_le_of_finrank_le
    (show A ≤ A ⊔ act ρ g A from le_sup_left) hm'
  apply Submodule.eq_of_le_of_finrank_le
  · exact sup_eq_left.mp hf.symm
  · rw [act_rank]

theorem halving (small : ∀ A : Submodule K V, (∀ g, act ρ g A = A) →
      A ≠ ⊥ → 2 * finrank K U ≤ finrank K A) (I : Submodule K V) :
    ∃ g : G, 2 * finrank K ↥(I ⊓ act ρ g U) ≤ finrank K I := by
  classical
  obtain ⟨A,ha,hmax⟩ := invariant_max ρ U
  have hnon : score ρ U A ≤ 0 := by
    apply Finset.sum_nonpos
    intro g _
    by_cases h : A = ⊥
    · subst A
      unfold excess
      rw [bot_inf_eq,finrank_bot]
      norm_num
    · have hdim := Submodule.finrank_mono
        (show A ⊓ act ρ g U ≤ act ρ g U from inf_le_right)
      rw [act_rank] at hdim
      have := small A ha h
      unfold excess
      omega
  apply Classical.byContradiction
  intro bad
  have hpos : 0 < score ρ U I := by
    apply Finset.sum_pos
    · intro g _
      have hh : finrank K I < 2 * finrank K ↥(I ⊓ act ρ g U) :=
        lt_of_not_ge (fun h => bad ⟨g,h⟩)
      unfold excess
      omega
    · exact Finset.univ_nonempty
  exact (not_lt.mpr ((hmax I).trans hnon)) hpos


/-- A finite collection of at most n translates with zero common intersection. -/
theorem empty_intersection (small : ∀ A : Submodule K V, (∀ g, act ρ g A = A) →
      A ≠ ⊥ → 2 * finrank K U ≤ finrank K A)
    (n : ℕ) (hn : finrank K V < 2^n) :
    ∃ s : Finset G, s.card ≤ n ∧
      ∀ v : V, (∀ g ∈ s, v ∈ act ρ g U) → v = 0 := by
  classical
  have aux (m : ℕ) : ∃ s : Finset G, ∃ I : Submodule K V, s.card ≤ m ∧
      2^m * finrank K I ≤ finrank K V ∧
      ∀ v : V, (∀ g ∈ s, v ∈ act ρ g U) → v ∈ I := by
    induction m with
    | zero => exact ⟨∅,⊤,by simp,by simp,fun v _ => Submodule.mem_top⟩
    | succ m ih =>
      obtain ⟨s,I,hs,hi,hmem⟩ := ih
      obtain ⟨g,hg⟩ := halving ρ U small I
      refine ⟨insert g s,I ⊓ act ρ g U,?_,?_,?_⟩
      · exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hs _)
      · rw [pow_succ,mul_assoc]
        exact (Nat.mul_le_mul_left _ hg).trans hi
      · intro v hv
        exact ⟨hmem v (fun j hj => hv j (Finset.mem_insert_of_mem hj)),
          hv g (Finset.mem_insert_self g s)⟩
  obtain ⟨s,I,hs,hi,hmem⟩ := aux n
  have hz : finrank K I = 0 := by
    by_contra h
    have hle : 2^n ≤ 2^n * finrank K I := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)
    exact (not_lt.mpr (hle.trans hi)) hn
  refine ⟨s,hs,?_⟩
  intro v hv
  have hm := hmem v hv
  rw [Submodule.finrank_eq_zero.mp hz, Submodule.mem_bot] at hm
  exact hm

end Orchard
