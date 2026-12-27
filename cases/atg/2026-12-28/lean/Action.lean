import Stars

/- Alternative loss O(t log N) instead of the constant factor in note G.
Here an arbitrary finite action satisfying irreducibility is sufficient. -/

open Module Submodule Finset
noncomputable section
namespace Orchard.Cover

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Group G] [Fintype G]

def excess (t : ℕ) (W A : Submodule K V) : ℤ :=
  (t:ℤ) * (finrank K ↥(A ⊓ W : Submodule K V) : ℤ) +
  (finrank K A : ℤ) - (t:ℤ) * (finrank K A : ℤ)

variable (t : ℕ)

lemma excess_sup_inf (W A B : Submodule K V) :
    excess t W A + excess t W B ≤ excess t W (A ⊔ B) + excess t W (A ⊓ B) := by
  have h : (A ⊓ W) ⊔ (B ⊓ W) ≤ (A ⊔ B) ⊓ W :=
    sup_le (inf_le_inf_right W le_sup_left) (inf_le_inf_right W le_sup_right)
  have hdim := Submodule.finrank_mono h
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (A ⊓ W) (B ⊓ W)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [show (A ⊓ W) ⊓ (B ⊓ W) = (A ⊓ B) ⊓ W by
    simp only [inf_assoc,inf_left_comm,inf_comm,inf_idem]
    rw [← inf_assoc,inf_idem]] at h1
  have he := Nat.mul_le_mul_left t hdim
  have he1 := congrArg (fun n : ℕ => t*n) h1
  have he2 := congrArg (fun n : ℕ => t*n) h2
  simp only [mul_add] at he1 he2
  unfold excess
  simp only [← Nat.cast_mul]
  omega

variable (ρ : G →* (V ≃ₗ[K] V)) (U : Submodule K V)

def score (A : Submodule K V) : ℤ := ∑ g : G, excess t (act ρ g U) A

lemma score_sup_inf (A B : Submodule K V) :
    score t ρ U A + score t ρ U B ≤ score t ρ U (A ⊔ B) + score t ρ U (A ⊓ B) := by
  unfold score
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun _ _ => excess_sup_inf t _ A B

omit [FiniteDimensional K V] in
lemma score_act (g : G) (A : Submodule K V) :
    score t ρ U (act ρ g A) = score t ρ U A := by
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft g)
  intro h
  change excess t (act ρ h U) A = excess t (act ρ (g*h) U) (act ρ g A)
  rw [act_mul]
  have hi : act ρ g A ⊓ act ρ g (act ρ h U) = act ρ g (A ⊓ act ρ h U) :=
    (Submodule.map_inf (ρ g).toLinearMap (ρ g).injective).symm
  unfold excess
  rw [hi, act_rank, act_rank]

lemma invariant_max :
    ∃ A : Submodule K V, (∀ g, act ρ g A = A) ∧
        ∀ B : Submodule K V, score t ρ U B ≤ score t ρ U A := by
  let P : ℤ → Prop := fun z => ∃ B : Submodule K V, score t ρ U B = z
  have hbd : ∃ b : ℤ, ∀ z : ℤ, P z → z ≤ b := by
    refine ⟨∑ _g : G, 2 * (finrank K V : ℤ), ?_⟩
    rintro _ ⟨B,rfl⟩
    apply sum_le_sum
    intro g _
    have hh := Submodule.finrank_le B
    have hh2 := Nat.mul_le_mul_left t (Submodule.finrank_mono
      (show B ⊓ act ρ g U ≤ B from inf_le_left))
    unfold excess
    simp only [← Nat.cast_mul]
    omega
  obtain ⟨c, ⟨B,hB⟩, hmax⟩ :=
    Int.exists_greatest_of_bdd (P := P) hbd ⟨_,⊥,rfl⟩
  have hc (S : Submodule K V) : score t ρ U S ≤ c := hmax _ ⟨S,rfl⟩
  let Q : ℤ → Prop := fun z => ∃ A : Submodule K V, score t ρ U A = c ∧
    (finrank K A : ℤ) = z
  have hbd' : ∃ b : ℤ, ∀ z : ℤ, Q z → z ≤ b := by
    refine ⟨finrank K V, ?_⟩
    rintro _ ⟨A,-,rfl⟩
    exact_mod_cast A.finrank_le
  obtain ⟨m,⟨A,hA,hm⟩,hMax⟩ :=
    Int.exists_greatest_of_bdd (P := Q) hbd' ⟨_,B,hB,rfl⟩
  refine ⟨A,?_,fun S => (hc S).trans (le_of_eq hA.symm)⟩
  intro g
  have hle := score_sup_inf t ρ U A (act ρ g A)
  rw [score_act, hA] at hle
  have hx : score t ρ U (A ⊔ act ρ g A) = c := by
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


theorem shrink (large : ∀ A : Submodule K V, (∀ g, act ρ g A = A) →
      A ≠ ⊥ → t * finrank K U + finrank K A ≤ t * finrank K A) (I : Submodule K V) :
    ∃ g : G, t * finrank K ↥(I ⊓ act ρ g U) + finrank K I ≤ t * finrank K I := by
  classical
  obtain ⟨A,ha,hmax⟩ := invariant_max t ρ U
  have hnon : score t ρ U A ≤ 0 := by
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
      have := large A ha h
      have := Nat.mul_le_mul_left t hdim
      unfold excess
      simp only [← Nat.cast_mul]
      omega
  apply Classical.byContradiction
  intro bad
  have hpos : 0 < score t ρ U I := by
    apply Finset.sum_pos
    · intro g _
      have hh : t * finrank K I < t * finrank K ↥(I ⊓ act ρ g U) + finrank K I :=
        lt_of_not_ge (fun h => bad ⟨g,h⟩)
      unfold excess
      simp only [← Nat.cast_mul]
      omega
    · exact Finset.univ_nonempty
  exact (not_lt.mpr ((hmax I).trans hnon)) hpos


theorem half_batch (ht : 0 < t) (large : ∀ A : Submodule K V, (∀ g, act ρ g A = A) →
      A ≠ ⊥ → t * finrank K U + finrank K A ≤ t * finrank K A) (B : Submodule K V) :
    ∃ s : Finset G, ∃ I : Submodule K V, s.card ≤ t ∧ 2 * finrank K I ≤ finrank K B ∧
      ∀ v : V, v ∈ B → (∀ g ∈ s, v ∈ act ρ g U) → v ∈ I := by
  classical
  have aux (j : ℕ) : ∃ s : Finset G, ∃ I : Submodule K V, s.card ≤ j ∧
      (t+j)*finrank K I ≤ t*finrank K B ∧
      ∀ v : V, v ∈ B → (∀ g ∈ s, v ∈ act ρ g U) → v ∈ I := by
    induction j with
    | zero => exact ⟨∅,B,by simp,by simp,fun _ h _ => h⟩
    | succ j ih =>
      obtain ⟨s,I,hs,hi,hmem⟩ := ih
      obtain ⟨g,hg⟩ := shrink t ρ U large I
      refine ⟨insert g s,I ⊓ act ρ g U,?_,?_,?_⟩
      · exact le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right hs _)
      · have le := Submodule.finrank_mono
          (show I ⊓ act ρ g U ≤ I from inf_le_left)
        have hmul := Nat.mul_le_mul_left j le
        rw [← add_assoc, add_mul,one_mul,add_mul]
        rw [add_mul] at hi
        omega
      · intro v hv h
        exact ⟨hmem v hv (fun k hk => h k (Finset.mem_insert_of_mem hk)),
          h g (Finset.mem_insert_self g s)⟩
  obtain ⟨s,I,hs,hi,hmem⟩ := aux t
  rw [← mul_two, mul_assoc] at hi
  exact ⟨s,I,hs,Nat.le_of_mul_le_mul_left hi ht,hmem⟩

theorem batches (ht : 0 < t) (large : ∀ A : Submodule K V, (∀ g, act ρ g A = A) →
      A ≠ ⊥ → t * finrank K U + finrank K A ≤ t * finrank K A)
    (n : ℕ) (hn : finrank K V < 2^n) :
    ∃ s : Finset G, s.card ≤ n*t ∧
      ∀ v : V, (∀ g ∈ s, v ∈ act ρ g U) → v = 0 := by
  classical
  have aux (m : ℕ) : ∃ s : Finset G, ∃ I : Submodule K V, s.card ≤ m*t ∧
      2^m * finrank K I ≤ finrank K V ∧
      ∀ v : V, (∀ g ∈ s, v ∈ act ρ g U) → v ∈ I := by
    induction m with
    | zero => exact ⟨∅,⊤,by simp,by simp,fun v _ => Submodule.mem_top⟩
    | succ m ih =>
      obtain ⟨s,I,hs,hi,hmem⟩ := ih
      obtain ⟨r,J,hr,hj,h⟩ := half_batch t ρ U ht large I
      refine ⟨s ∪ r,J,?_,?_,?_⟩
      · rw [Nat.succ_mul]
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs hr)
      · rw [pow_succ,mul_assoc]
        exact (Nat.mul_le_mul_left _ hj).trans hi
      · intro v hv
        exact h v (hmem v (fun j h1 => hv j (Finset.mem_union_left _ h1)))
          (fun j h1 => hv j (Finset.mem_union_right _ h1))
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

theorem matrix_recovery (ht : 0 < t)
    (irred : ∀ A : Submodule K V, (∀ g, act ρ g A = A) → A ≠ ⊥ → A = ⊤)
    (P : V →ₗ[K] V)
    (hr : finrank K V ≤ t * finrank K (LinearMap.range P))
    (n : ℕ) (hn : finrank K V < 2^n) :
    ∃ s : Finset G, s.card ≤ n*t ∧ ∃ A : s → V →ₗ[K] V,
      (∑ g : s, (A g).comp (P.comp (ρ g.val).symm.toLinearMap)) = LinearMap.id := by
  classical
  have large (W : Submodule K V) (hw : ∀ g, act ρ g W = W) (hne : W ≠ ⊥) :
      t*finrank K (LinearMap.ker P) + finrank K W ≤ t*finrank K W := by
    rw [irred W hw hne,finrank_top]
    have hd := congrArg (fun k : ℕ => t*k) P.finrank_range_add_finrank_ker
    simp only [mul_add] at hd
    omega
  obtain ⟨s,hs,h⟩ := batches t ρ (LinearMap.ker P) ht large n hn
  let B : s → V →ₗ[K] V := fun g => P.comp (ρ g.val).symm.toLinearMap
  let T : V →ₗ[K] (s → V) := LinearMap.pi B
  have hk : LinearMap.ker T = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply h v
    intro g hg
    refine ⟨(ρ g).symm v,?_,(ρ g).apply_symm_apply v⟩
    exact congrFun hv ⟨g,hg⟩
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective hk
  let A : s → V →ₗ[K] V := fun g => L.comp (LinearMap.single K (fun _ : s => V) g)
  refine ⟨s,hs,A,?_⟩
  ext v
  rw [LinearMap.sum_apply]
  change (∑ i, L (Pi.single i (T v i))) = v
  rw [← map_sum, Finset.univ_sum_single]
  exact LinearMap.congr_fun hL v

end Orchard.Cover
