import Rate
import Mathlib.Tactic.FinCases

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Readable

variable {X Y R E Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [DecidableEq Z]
  [Fintype R] [Fintype E] {M N : ℕ}

/-- The two-letter inverse is used at b, while b' contracts by the all-ones map. -/
def invEto (κ : ℚ) (x y : Bit) : ℚ :=
  (if x=y then (if x=0 then 1 else κ) else -1) / (κ-1)

lemma inv_bit (κ : ℚ) (hk : κ ≠ 1) (x z : Bit) :
    ∑ y, eto κ x y * invEto κ y z = if x=z then 1 else 0 := by
  have d := sub_ne_zero.mpr hk
  rw [Fin.sum_univ_two]
  fin_cases x <;> fin_cases z <;>
    norm_num [eto,invEto] <;> field_simp <;> ring

lemma inv_bits (κ : ℚ) (hk : κ ≠ 1) (n : ℕ) (x z : Bits n) :
    ∑ y, copies n (eto κ) x y * copies n (invEto κ) y z = if x=z then 1 else 0 := by
  have eq := Fintype.prod_sum (ι:=Fin n) (κ:=fun _ => Bit)
    (fun i y => eto κ (x i) y * invEto κ y (z i))
  simp only [inv_bit κ hk,prod_boole,mem_univ,forall_const,prod_mul_distrib] at eq
  simpa only [copies,funext_iff] using eq.symm

lemma supply (D B : Z → Z → ℚ)
    (h : ∀ i j, (∑ t, D i t * B t j) = if i=j then 1 else 0)
    (f : E → Z) (A : Z → ℚ) (G : E → ℚ) :
    (∑ t, ∑ z, D z t * A z * (∑ e, B t (f e) * G e)) =
      ∑ e, A (f e) * G e := by
  have part (z : Z) :
      (∑ t, D z t * A z * (∑ e, B t (f e) * G e)) =
      ∑ e, if z=f e then A z * G e else 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro e _
    calc
      _ = (∑ t, D z t * B t (f e)) * (A z * G e) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t _
        ring
      _ = _ := by rw [h, ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp_rw [part]
  rw [Finset.sum_comm]
  simp

lemma absorb [DecidableEq X] [DecidableEq R]
    {C : X → Y → ℚ} (h : Step C R E) (r : R)
    (D B : Z → Z → ℚ) (he : ∀ i j, (∑ t, D i t * B t j) = if i=j then 1 else 0)
    (hc : Fintype.card (R × E) ≤ Fintype.card Z)
    (hm : Fintype.card X = M) (hn : Fintype.card Y = N) :
    Admits (pairWeight C D) 1 M N := by
  classical
  obtain ⟨a,b,c,h⟩ := h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  let ix := (Fintype.equivFinOfCardEq hm).symm
  let iy := (Fintype.equivFinOfCardEq hn).symm
  let A := Function.extend f a (fun _ _ _ _ => (0:ℚ))
  let A' := Function.extend f b (fun _ _ _ _ => (0:ℚ))
  let W (t : Z) (y : Y) := ∑ e, B t (f e) * c e y r
  have proj (v w : Fin M) (y : Y) :
      (∑ t, ∑ x, ∑ z, pairWeight C D (x,z) (y,t) *
        A z x r (ix v) * A' z x r (ix w) * W t y) = if v=w then 1 else 0 := by
    rw [Finset.sum_comm]
    have sub (x : X) :
        (∑ t, ∑ z, pairWeight C D (x,z) (y,t) *
          A z x r (ix v) * A' z x r (ix w) * W t y) =
        ∑ e, C x y * a e x r (ix v) * b e x r (ix w) * c e y r := by
      let F (z : Z) := C x y * A z x r (ix v) * A' z x r (ix w)
      calc
        _ = ∑ t, ∑ z, D z t * F z * W t y := by
          apply sum_congr rfl
          intro t _
          apply sum_congr rfl
          intro z _
          simp only [pairWeight,F]
          ring
        _ = ∑ e, F (f e) * c e y r := supply D B he f F (fun e => c e y r)
        _ = _ := by simp [F,A,A',f.injective.extend_apply]
    simp_rw [sub]
    rw [Finset.sum_comm,h]
    simp
  refine ⟨fun _ x v => A x.2 x.1 r (ix v),
    fun _ x w => A' x.2 x.1 r (ix w),
    fun _ y u => if y.1 = iy u then W y.2 y.1 else 0,
    fun _ y u => if y.1 = iy u then 1 else 0,?_⟩
  intro v w u u'
  rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem (iy u') (mem_univ _)]
  · by_cases e : u'=u
    · subst u'
      simpa only [Fintype.sum_prod_type, Fintype.sum_unique,eq_self_iff_true,ite_true,
        mul_one,and_true] using proj v w (iy u)
    · simp [e,Ne.symm e]
  · intro y _ hy
    simp [hy]

lemma concat {C : Bit → Bit → ℚ} {n t : ℕ}
    (h : Admits (pairWeight (copies n C) (copies t C)) 1 M N) :
    Admits (copies (n+t) C) 1 M N := by
  obtain ⟨a,b,c,d,he⟩ := h
  let f : Bits (n+t) ≃ Bits n × Bits t := (Fin.appendEquiv n t).symm
  have eq (x y : Bits (n+t)) :
      copies (n+t) C x y = pairWeight (copies n C) (copies t C) (f x) (f y) := by
    unfold copies
    rw [Fin.prod_univ_add]
    rfl
  refine ⟨fun j x => a j (f x),fun j x => b j (f x),fun j y => c j (f y),
    fun j y => d j (f y),?_⟩
  intro v w u u'
  rw [← he v w u u']
  apply Fintype.sum_equiv f
  intro y
  apply sum_congr rfl
  intro e _
  apply Fintype.sum_equiv f
  intro x
  rw [eq]

lemma independent_one (n : ℕ) :
    Admits (copies n (eto 1)) 1 (2^n) (2^n) := by
  have step : Step (copies n (eto 1)) Unit Unit := by
    refine ⟨fun _ x _ v => if x=v then 1 else 0,
      fun _ x _ w => if x=w then 1 else 0, fun _ _ _ => 1,?_⟩
    intro y r s g v w
    have eq (x : Bits n) : copies n (eto 1) x y = 1 := by simp [copies,eto]
    rw [Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_unique, Finset.sum_eq_single_of_mem v (mem_univ _)]
    · simp [eq,Subsingleton.elim r s, Subsingleton.elim r g]
    · intro x _ hx
      simp [hx]
  have cards : Fintype.card (Bits n) = 2^n := by simp [Bits,Words,Bit,Fintype.card_fun]
  exact use_step step () (by simp) cards cards

theorem self_supply (κ : ℚ) (hnz : κ ≠ 0) (hne : κ ≠ 1) (h t : ℕ) (hh : 1 ≤ h)
    (ht : 8*h^2 ≤ t) : Admits (copies (h^3+t) (eto κ)) 1 (2^(h^3)) (2^(h^3)) := by
  have cards (m : ℕ) : Fintype.card (Bits m) = 2 ^ m := by simp [Bits,Words,Bit,Fintype.card_fun]
  have hc (x y : Bit) : eto κ x y ≠ 0 := by unfold eto; split <;> simp [hnz]
  have hc' : ∀ x y, copies h (eto κ) x y ≠ 0 :=
    fun x y => Finset.prod_ne_zero_iff.mpr (fun _ _ => hc _ _)
  have hs := rounds h (parallel h (Fintype.equivFinOfCardEq (cards h)) _ hc')
  let e : (Fin h × Fin h × Fin h) ≃ Fin (h^3) :=
    Fintype.equivOfCardEq (by simp; ring)
  have r := step_equiv (pack h e) (pack h e) (cubed h (eto κ) e) hs
  have enough : budget h ≤ Fintype.card (Bits t) := by
    rw [cards]
    exact (budget_bound hh).trans (Nat.pow_le_pow_right (by decide) ht)
  exact concat (absorb r (fun _ _ => 0) _ _ (inv_bits κ hne t) enough (cards _) (cards _))

def size (h : ℕ) := h^3 + 8*h^2

lemma fit {n k : ℕ} (hk : 1 ≤ k) (hn : size (39*k) ≤ n) :
    ∃ h : ℕ, 1 ≤ h ∧ size h ≤ n ∧ k*n ≤ (k+1)*h^3 := by
  let p := fun z => size z ≤ n
  let h := Nat.findGreatest p n
  have mono (z : ℕ) : z ≤ size z := by
    by_cases hz : z=0
    · simp [hz]
    have one : 1 ≤ z^2 := by simpa using Nat.pow_le_pow_left (show 1 ≤ z by omega) 2
    have hz3 := Nat.mul_le_mul_left z one
    unfold size
    nlinarith
  have h0 : 39*k ≤ n := (mono _).trans hn
  have hl : 39*k ≤ h := Nat.le_findGreatest (P:=p) h0 hn
  have hi : size h ≤ n := Nat.findGreatest_spec (P:=p) h0 hn
  have hnext : n < size (h+1) := by
    by_contra! too
    have hg := Nat.le_findGreatest (P:=p) ((mono _).trans too) too
    exact (Nat.not_succ_le_self h) hg
  have h1 : 1 ≤ h := by omega
  have h2 := Nat.mul_le_mul_left h h1
  have hh : size (h+1) ≤ h^3 + 39*h^2 := by
    unfold size
    nlinarith
  refine ⟨h,h1,hi,?_⟩
  have h3 := Nat.mul_le_mul_left k (hnext.le.trans hh)
  have h4 := Nat.mul_le_mul_right (h^2) hl
  nlinarith

/-- For every accuracy index k, ALL large n work, with no auxiliary copies.
Both outputs simultaneously have at least k/(k+1) bits per input. -/
theorem unassisted_all (κ : ℚ) (hκ : κ ≠ 0) (k : ℕ) (hk : 1 ≤ k)
    (n : ℕ) (hn : size (39*k) ≤ n) :
    ∃ l : ℕ, k*n ≤ (k+1)*l ∧ Admits (copies n (eto κ)) 1 (2^l) (2^l) := by
  by_cases h : κ=1
  · subst κ
    exact ⟨n,Nat.mul_le_mul_right n (Nat.le_succ _),independent_one n⟩
  obtain ⟨a,ha,hs,he⟩ := fit hk hn
  unfold size at hs
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show a^3 ≤ n by omega)
  refine ⟨a^3,he,?_⟩
  rw [ht]
  exact self_supply κ hκ h a t ha (by omega)

#print axioms absorb
#print axioms self_supply
#print axioms unassisted_all
end Readable
