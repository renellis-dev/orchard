import Recovery
import Mathlib.Tactic.Ring

/-!
A cut is specified by its column block, its group action, its rank and
the rule that applies an arbitrary block endomorphism after projection.
The proof uses explicit hypotheses for the elementary cut identities.
The concrete Schur functor and its realization on tensors are outside
this file.
-/
open Module Finset
noncomputable section
namespace Orchard

variable {K V G : Type} [Field K] [AddCommGroup V] [Module K V]
    [Group G] [Fintype G]

structure Cut (ρ : G →* (V ≃ₗ[K] V)) where
  n : ℕ
  d : ℕ
  action : G →* ((Fin n → K) ≃ₗ[K] (Fin n → K))
  post : Module.End K (Fin n → K) →ₗ[K] Module.End K V
  rank : V → ℕ
  rank_zero : rank 0 = 0
  rank_add : ∀ v w, rank (v+w) ≤ rank v + rank w
  col : V → Submodule K (Fin n → K)
  col_bound : ∀ v, finrank K (col v) ≤ rank v
  min_dim : ∀ B : Submodule K (Fin n → K), (∀ g, act action g B = B) →
    B ≠ ⊥ → d ≤ finrank K B
  equivariant : ∀ v g, ρ g (post LinearMap.id v) = post LinearMap.id (ρ g v)
  kill : ∀ v g L, act action g (col v) ≤ LinearMap.ker L →
    post L (ρ g v) = 0

variable {ρ : G →* (V ≃ₗ[K] V)}

def Safe (a b : Cut ρ) : Prop :=
  ∀ L g v, b.rank (a.post L (ρ g v)) ≤ b.rank v

def project : List (Cut ρ) → V → V
  | [], v => v
  | a :: l, v => project l (a.post LinearMap.id v)

omit [Fintype G] in
lemma sum_rank (b : Cut ρ) {ι : Type} (s : Finset ι) (f : ι → V)
    (r : ℕ) (h : ∀ i, b.rank (f i) ≤ r) :
    b.rank (∑ i ∈ s, f i) ≤ s.card*r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [b.rank_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_not_mem hi, Nat.succ_mul]
    exact (b.rank_add _ _).trans ((Nat.add_le_add (h i) ih).trans_eq (Nat.add_comm _ _))

theorem remove_one (a : Cut ρ) (u : ℕ) (hdim : a.n < 2^u)
    (t : V) (ht : 2*a.rank t ≤ a.d) :
    ∃ R : Module.End K V, R t = 0 ∧
      (∀ v, (∀ g, ρ g v = v) → R v = a.post LinearMap.id v) ∧
      (∀ b, Safe a b → ∀ v, b.rank (R v) ≤ u * b.rank v) := by
  have small : ∀ B : Submodule K (Fin a.n → K), (∀ g, act a.action g B = B) →
      B ≠ ⊥ → 2 * finrank K (a.col t) ≤ finrank K B := by
    intro B hb hn
    exact ((Nat.mul_le_mul_left 2 (a.col_bound t)).trans ht).trans (a.min_dim B hb hn)
  have hpow : finrank K (Fin a.n → K) < 2^u := by simpa using hdim
  obtain ⟨s,hs,A,hA,hkill⟩ := recover a.action (a.col t) small u hpow
  let R : Module.End K V := ∑ g : s, (a.post (A g)).comp (ρ g.val).toLinearMap
  refine ⟨R,?_,?_,?_⟩
  · unfold R
    rw [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun g _ => a.kill t g.val (A g) (hkill g)
  · intro v hv
    unfold R
    rw [LinearMap.sum_apply]
    calc
      _ = ∑ g : s, a.post (A g) v := by
        apply Finset.sum_congr rfl
        intro g _
        change a.post (A g) (ρ g.val v) = _
        rw [hv]
      _ = _ := by rw [← LinearMap.sum_apply, ← map_sum, hA]
  · intro b hb v
    unfold R
    rw [LinearMap.sum_apply]
    have hcard : (Finset.univ : Finset s).card ≤ u := by simpa using hs
    apply le_trans _ (Nat.mul_le_mul_right (b.rank v) hcard)
    apply sum_rank
    intro g
    exact hb (A g) g.val v

/-- Abstract invariant-sum obstruction, by induction over ordered cuts. -/
theorem peeling (u : ℕ) (hu : 0 < u) (l : List (Cut ρ)) (hl : l.Pairwise Safe)
    (hdim : ∀ a ∈ l, a.n < 2^u)
    (t : Cut ρ → V) (v : V) (hv : ∀ g, ρ g v = v) (hsum : v = (l.map t).sum)
    (hsmall : ∀ a ∈ l, 2*u^l.length*a.rank (t a) < a.d) :
    project l v = 0 := by
  induction l generalizing t v with
  | nil => simpa [project] using hsum
  | cons a l ih =>
    obtain ⟨ha,hl'⟩ := List.pairwise_cons.mp hl
    have h0 := hsmall a (by simp)
    have h1 : 2*a.rank (t a) ≤ a.d := by
      calc
        2*a.rank (t a) ≤ (2*a.rank (t a)) * u^(a::l).length :=
          Nat.le_mul_of_pos_right _ (pow_pos hu _)
        _ = _ := by ring
        _ ≤ a.d := h0.le
    obtain ⟨R,hzero,hfix,hbound⟩ := remove_one a u (hdim a (by simp)) (t a) h1
    change project l (a.post LinearMap.id v) = 0
    refine ih hl' (fun b hb => hdim b (List.mem_cons_of_mem _ hb))
      (R ∘ t) _ ?_ ?_ ?_
    · intro g
      rw [a.equivariant, hv]
    · rw [← hfix v hv, hsum, List.map_cons, List.sum_cons, map_add, hzero,
        zero_add, map_list_sum, List.map_map]
    · intro b hb
      have hlt := hsmall b (List.mem_cons_of_mem a hb)
      rw [List.length_cons,pow_succ] at hlt
      calc
        _ ≤ 2 * u ^ l.length * (u * b.rank (t b)) :=
          Nat.mul_le_mul_left _ (hbound b (ha b hb) (t b))
        _ = 2 * (u ^ l.length * u) * b.rank (t b) := by ring
        _ < b.d := hlt


/--
If each decomposition supported on small input types gives an exact
low-rank decomposition as in Lemma 1, then some input type passes all
cut thresholds at once.  The bridge from an arithmetic witness to
"transfer" is a separate hypothesis here.
-/
theorem joint_threshold {M : Type} (u J K₀ b : ℕ) (hu : 0 < u)
    (l : List (Cut ρ)) (hl : l.Pairwise Safe)
    (hdim : ∀ a ∈ l, a.n < 2^u) (v : V) (hv : ∀ g, ρ g v = v)
    (hpresent : project l v ≠ 0) (size : M → Cut ρ → ℕ)
    (transfer : ∀ cap : Cut ρ → ℕ, (∀ μ, ∃ a ∈ l, size μ a ≤ cap a ∧
      2*u^l.length*(b*(J*K₀*cap a)) < a.d) →
      ∃ t : Cut ρ → V, v = (l.map t).sum ∧
        ∀ a ∈ l, a.rank (t a) ≤ b*(J*K₀*cap a))
    (hd : ∀ a ∈ l, 0 < a.d) (hJ : 0 < J) (hK : 0 < K₀) (hb : 0 < b) :
    ∃ μ, ∀ a ∈ l, a.d ≤ 2*u^l.length*(b*(J*K₀*size μ a)) := by
  classical
  let c := 2*u^l.length * (b*(J*K₀))
  have hc : 0 < c := by unfold c; positivity
  let cap : Cut ρ → ℕ := fun a => (a.d - 1)/c
  have he (m : ℕ) : 2*u^l.length*(b*(J*K₀*m)) = c*m := by
    unfold c; ring
  have hcap (a : Cut ρ) (ha : a ∈ l) :
      2*u^l.length*(b*(J*K₀*cap a)) < a.d := by
    rw [he]
    have hle : c * cap a ≤ a.d - 1 := Nat.mul_div_le _ _
    have := hd a ha
    omega
  apply Classical.byContradiction
  intro hbad
  have hbad' : ∀ μ, ∃ a ∈ l, size μ a ≤ cap a ∧
        2*u^l.length*(b*(J*K₀*cap a)) < a.d := by
    intro μ
    have hf : ¬ ∀ a ∈ l, a.d ≤ 2*u^l.length*(b*(J*K₀*size μ a)) :=
      fun h => hbad ⟨μ,h⟩
    push_neg at hf
    obtain ⟨a,ha,hlt⟩ := hf
    refine ⟨a,ha,?_,hcap a ha⟩
    rw [he] at hlt
    apply (Nat.le_div_iff_mul_le hc).mpr
    rw [mul_comm]
    omega
  obtain ⟨t,hsum,hrank⟩ := transfer cap hbad'
  apply hpresent
  apply peeling u hu l hl hdim t v hv hsum
  intro a ha
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (hrank a ha)) (hcap a ha)

end Orchard
