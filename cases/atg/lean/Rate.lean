import Reuse

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Readable

variable {X Y R E : Type} [Fintype X] [Fintype Y] {J M N : ℕ}

/-- The actual four-site equations for J direct copies of a weighted pair tensor.
Each map sees only its own input and the common direct-summand index. -/
def Admits (C : X → Y → ℚ) (J M N : ℕ) : Prop :=
  ∃ (a b : Fin J → X → Fin M → ℚ) (c d : Fin J → Y → Fin N → ℚ),
    ∀ v w : Fin M, ∀ u u' : Fin N,
    (∑ y, ∑ e, ∑ x, C x y * a e x v * b e x w * c e y u * d e y u') =
      if v=w ∧ u=u' then 1 else 0

lemma upper {C : X → Y → ℚ} (h : Admits C J M N) :
    M*N ≤ J * (Fintype.card X * Fintype.card Y) := by
  obtain ⟨a,b,c,d,h⟩ := h
  let L : Matrix (Fin M × Fin N) (Y × Fin J × X) ℚ := Matrix.of fun p t =>
    C t.2.2 t.1 * a t.2.1 t.2.2 p.1 * c t.2.1 t.1 p.2
  let H : Matrix (Y × Fin J × X) (Fin M × Fin N) ℚ := Matrix.of fun t p =>
    b t.2.1 t.2.2 p.1 * d t.2.1 t.1 p.2
  have he : L * H = 1 := by
    ext ⟨v,u⟩ ⟨w,u'⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
    rw [← h]
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro x _
    simp only [L,H,of_apply]
    ring
  have bound := (rank_mul_le_left L H).trans (rank_le_card_width L)
  simpa [he,mul_comm,mul_assoc,mul_left_comm] using bound

lemma use_step [Fintype R] [Fintype E] [DecidableEq X] [DecidableEq R]
    {C : X → Y → ℚ} (h : Step C R E)
    (r : R) (hc : Fintype.card (R × E) = J)
    (hm : Fintype.card X = M) (hn : Fintype.card Y = N) : Admits C J M N := by
  obtain ⟨a,b,c,h⟩ := h
  let ej := (Fintype.equivFinOfCardEq hc).symm
  let ix := (Fintype.equivFinOfCardEq hm).symm
  let iy := (Fintype.equivFinOfCardEq hn).symm
  classical
  refine ⟨fun j x v => a (ej j) x r (ix v),
          fun j x w => b (ej j) x r (ix w),
          fun j y u => if y = iy u then c (ej j) y r else 0,
          fun _ y u' => if y = iy u' then 1 else 0,?_⟩
  intro v w u u'
  rw [Finset.sum_eq_single_of_mem (iy u') (mem_univ _)]
  · by_cases eq : u=u'
    · subst u'
      simp only [if_pos rfl,mul_one]
      let f (i : R × E) := ∑ x, C x (iy u) * a i x r (ix v) * b i x r (ix w) * c i (iy u) r
      have out : (∑ i, f i) = if v=w ∧ u=u then 1 else 0 := by
        simpa only [f,Equiv.apply_eq_iff_eq,eq_self_iff_true,true_and,and_true] using
          h (iy u) r r r (ix v) (ix w)
      simpa only [f,eq_self_iff_true,and_true,ite_true,mul_one] using (ej.sum_comp f).trans out
    · simp [eq,Ne.symm eq]
  · intro y _ hy
    simp [hy]

abbrev Bit := Fin 2
abbrev Bits (n : ℕ) := Words n Bit
abbrev Batch (h : ℕ) := Words h (Bits h)
abbrev Array3 (h : ℕ) := Words h (Batch h)

def pack (h : ℕ) (e : (Fin h × Fin h × Fin h) ≃ Fin (h^3)) :
    Bits (h^3) ≃ Array3 h :=
  (e.symm.arrowCongr (Equiv.refl Bit)).trans
    ((Equiv.curry (Fin h) (Fin h × Fin h) Bit).trans
      ((Equiv.refl (Fin h)).arrowCongr (Equiv.curry (Fin h) (Fin h) Bit)))

lemma cubed (h : ℕ) (C : Bit → Bit → ℚ) (e : (Fin h × Fin h × Fin h) ≃ Fin (h^3))
    (x y : Bits (h^3)) :
    copies (h^3) C x y =
      copies h (copies h (copies h C)) (pack h e x) (pack h e y) := by
  have he := e.prod_comp (fun i => C (x i) (y i))
  simp only [Fintype.prod_prod_type] at he
  exact he.symm

def budget (h : ℕ) := Fintype.card (Batch h × Words h (Fuel h (2^h)))

lemma cubic_extraction (C : Bit → Bit → ℚ) (hc : ∀ x y, C x y ≠ 0) (h : ℕ) :
    Admits (copies (h^3) C) (budget h) (2^(h^3)) (2^(h^3)) := by
  have cards (m : ℕ) : Fintype.card (Bits m) = 2 ^ m := by simp [Bits,Words,Bit,Fintype.card_fun]
  have hc' : ∀ x y, copies h C x y ≠ 0 :=
    fun x y => Finset.prod_ne_zero_iff.mpr (fun _ _ => hc _ _)
  have hs := rounds h (parallel h (Fintype.equivFinOfCardEq (cards h)) (copies h C) hc')
  let e : (Fin h × Fin h × Fin h) ≃ Fin (h^3) :=
    Fintype.equivOfCardEq (by simp; ring)
  have r := step_equiv (pack h e) (pack h e) (cubed h C e) hs
  exact use_step r (fun _ _ => 0) rfl (cards _) (cards _)

lemma budget_eq (h : ℕ) : budget h =
    (2^h)^h * (2^h * (h * (6*(2^h)^2)+1))^h := by
  simp [budget,Batch,Bits,Bit,Words,Fuel,samples,Fintype.card_fun]

lemma budget_pos (h : ℕ) : 0 < budget h := by
  rw [budget_eq]
  positivity

lemma budget_bound {h : ℕ} (hh : 1 ≤ h) : budget h ≤ 2^(8*h^2) := by
  have h1 : h ≤ 2^h := Nat.le_of_lt Nat.lt_two_pow_self
  have h2 : h * (6*(2^h)^2)+1 ≤ 2^(6*h) := by
    calc
      _ ≤ 2^h * (6*(2^h)^2)+1 := by gcongr
      _ ≤ 2^(3+3*h) := by
        rw [pow_add, Nat.mul_comm 3 h, pow_mul]
        have k : (1:ℕ) ≤ (2^h)^3 := Nat.succ_le_of_lt (by positivity)
        nlinarith
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  rw [budget_eq]
  calc
    _ ≤ (2^h)^h * (2^h * 2^(6*h))^h := by gcongr
    _ = 2^(8*h^2) := by
      rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_add]
      ring_nf

/-- Integer, logarithm-free formulation of the upper bound and arbitrarily
small overhead for *full* output dimensions. At tolerance 1/k the lower
witness has J^k ≤ 2^n. No spectral comparison is assumed. -/
def RateTwo (C : Bit → Bit → ℚ) : Prop :=
  (∀ n J M N, Admits (copies n C) J M N → M*N ≤ J * (2^n * 2^n)) ∧
  (∀ k : ℕ, 1 ≤ k → ∃ n J, k ≤ n ∧ 0 < J ∧ J^k ≤ 2^n ∧
    Admits (copies n C) J (2^n) (2^n))

theorem full_rate (C : Bit → Bit → ℚ) (hc : ∀ x y, C x y ≠ 0) : RateTwo C := by
  constructor
  · intro n J M N a
    simpa [Words,Bit,Fintype.card_fun] using upper a
  · intro k hk
    let h := 8*k
    have hh : 1 ≤ h := by unfold h; omega
    have hh2 : 1 ≤ h^2 := by simpa using Nat.pow_le_pow_left hh 2
    have hkn : k ≤ h^3 := by
      calc
        k ≤ h := by unfold h; omega
        _ ≤ h^2*h := by simpa using Nat.mul_le_mul_right h hh2
        _ = h^3 := by ring
    refine ⟨h^3,budget h,hkn,budget_pos h,?_,cubic_extraction C hc h⟩
    calc
      _ ≤ (2^(8*h^2))^k := Nat.pow_le_pow_left (budget_bound hh) _
      _ = 2^(h^3) := by
        rw [← pow_mul]
        unfold h
        ring_nf

def eto (k : ℚ) (x y : Bit) : ℚ := if x=0 ∧ y=0 then k else 1

theorem question_C11 (k : ℚ) (hk : k ≠ 0) : RateTwo (eto k) := by
  apply full_rate
  intro x y
  unfold eto
  split <;> simp [hk]

#print axioms upper
#print axioms cubic_extraction
#print axioms full_rate
#print axioms question_C11
end Readable
