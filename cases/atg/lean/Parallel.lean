import Interpolation

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Readable

variable {X Y R J A B : Type} {p q : ℕ}

abbrev Words (n : ℕ) (Z : Type) := Fin n → Z

def copies (n : ℕ) (C : X → Y → ℚ) (x : Words n X) (y : Words n Y) : ℚ :=
  ∏ i, C (x i) (y i)

/-- A protocol at sites a,a',b supplied with a joint label in R × J. The
fourth site b' keeps y. Site b must also keep y, but may condition on it.
The output recovers a fresh label in R, independent of both output pairs. -/
def Step (C : X → Y → ℚ) (R J : Type) [Fintype X] [Fintype R] [Fintype J]
    [DecidableEq X] [DecidableEq R] : Prop :=
  ∃ (a b : R × J → X → R → X → ℚ) (c : R × J → Y → R → ℚ),
    ∀ (y : Y) (r s g : R) (v w : X),
      (∑ e : R × J, ∑ x : X, C x y * a e x r v * b e x s w * c e y g) =
      if r=s ∧ r=g ∧ v=w then 1 else 0

def samples (p q : ℕ) := p*(6*q^2)+1

lemma aggregate_bottom (a : X ≃ Fin q) (x v w g : Words p X)
    (h : ∀ i, matchIndex a (x i) (v i) (w i) (g i)) :
    p*base q = (∑ i, exponent a (x i) (v i) (w i) (g i)) ↔ x=g ∧ v=w := by
  have lower (i : Fin p) : base q ≤ exponent a (x i) (v i) (w i) (g i) :=
    (exp_bottom a _ _ _ _ (h i)).1
  have eq : (∑ _i : Fin p, base q) = p*base q := by simp
  rw [← eq, Finset.sum_eq_sum_iff_of_le (fun i _ => lower i)]
  constructor
  · intro hv
    exact ⟨funext fun i => ((exp_bottom a _ _ _ _ (h i)).2.mp (hv i (by simp))).1,
           funext fun i => ((exp_bottom a _ _ _ _ (h i)).2.mp (hv i (by simp))).2⟩
  · rintro ⟨rfl,rfl⟩ i _
    exact (exp_bottom a _ _ _ _ (h i)).2.mpr ⟨rfl,rfl⟩

lemma parallel_eval (a : X ≃ Fin q) (C : X → Y → ℚ)
    (z : ℚ) (x v w g : Words p X) (y : Words p Y) :
    (∑ t : Words p (Fin (2*q)), copies p C x y *
      (∏ i, first a z (t i) (x i) (v i)) *
      (∏ i, second a z (t i) (x i) (w i)) *
      (∏ i, third a C z (t i) (y i) (g i))) =
      if ∀ i, matchIndex a (x i) (v i) (w i) (g i)
      then (copies p C x y / copies p C g y) *
        z ^ (∑ i, exponent a (x i) (v i) (w i) (g i))
      else 0 := by
  have h := Fintype.prod_sum (ι := Fin p) (κ := fun _ => Fin (2*q))
    (fun i t => C (x i) (y i) * first a z t (x i) (v i) *
      second a z t (x i) (w i) * third a C z t (y i) (g i))
  simp only [local_sum, Finset.prod_ite_zero,mem_univ,forall_const,
    Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum] at h
  exact h.symm

lemma parallel_main [DecidableEq X] (a : X ≃ Fin q) (C : X → Y → ℚ) (hc : ∀ x y, C x y ≠ 0)
    (x v w g : Words p X) (y : Words p Y) :
    (∑ k : Fin (samples p q), coef (p*base q) k *
      ∑ t : Words p (Fin (2*q)), copies p C x y *
      (∏ i, first a (node k) (t i) (x i) (v i)) *
      (∏ i, second a (node k) (t i) (x i) (w i)) *
      (∏ i, third a C (node k) (t i) (y i) (g i))) =
      if x=g ∧ v=w then 1 else 0 := by
  simp_rw [parallel_eval]
  by_cases h : ∀ i, matchIndex a (x i) (v i) (w i) (g i)
  · simp only [if_pos h]
    have hk : p * base q < samples p q := by
      apply Nat.lt_succ_of_le
      exact Nat.mul_le_mul_left p (Nat.mul_le_mul_right _ (by decide : 3 ≤ 6))
    have hj : (∑ i, exponent a (x i) (v i) (w i) (g i)) < samples p q := by
      apply Nat.lt_succ_of_le
      simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin p))
        (fun i => exponent a (x i) (v i) (w i) (g i)) (6*q^2)
        (fun i _ => degree_top (w := idx a (w i)) (a (x i)).isLt (a (v i)).isLt (a (g i)).isLt)
    simp_rw [mul_left_comm (coef _ _) (copies p C x y / copies p C g y)]
    rw [← Finset.mul_sum, lagrange hk hj]
    simp only [aggregate_bottom a x v w g h]
    split
    · next he =>
        obtain ⟨rfl,rfl⟩ := he
        have hne : copies p C x y ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hc _ _)
        simp [hne]
    · simp
  · have fail : ¬(x=g ∧ v=w) := by
      rintro ⟨rfl,rfl⟩
      exact h (fun _ => by unfold matchIndex; exact Nat.add_comm _ _)
    simp [h,fail]

/-- One parallel round, including the returned R-label. There are 2q
inner interpolation nodes here. The note uses 2q-1 and an extra truncation. -/
abbrev Fuel (p q : ℕ) := Words p (Fin 2) × Fin (samples p q)

theorem parallel [Fintype X] [DecidableEq X] (p : ℕ)
    (a : X ≃ Fin q) (C : X → Y → ℚ) (hc : ∀ x y, C x y ≠ 0) :
    Step (copies p C) (Words p X) (Fuel p q) := by
  let R := Words p X
  let E := Fin (samples p q) × Words p (Fin (2*q))
  have card : Fintype.card (R × Fuel p q) = Fintype.card E := by
    have hx : Fintype.card X = q := by simpa using Fintype.card_congr a
    simp [R,Fuel,Words,E,Fintype.card_fun,hx,mul_pow]
    ring
  let e : (R × Fuel p q) ≃ E := Fintype.equivOfCardEq card
  let A := fun (d : E) (x r v : R) => if x = r then
    coef (p*base q) d.1 * ∏ i, first a (node d.1) (d.2 i) (x i) (v i) else 0
  let B := fun (d : E) (x s w : R) => if x = s then
    ∏ i, second a (node d.1) (d.2 i) (x i) (w i) else 0
  let D := fun (d : E) (y : Words p Y) (g : R) =>
    ∏ i, third a C (node d.1) (d.2 i) (y i) (g i)
  refine ⟨A ∘ e,B ∘ e,D ∘ e,?_⟩
  intro y r s g v w
  let term := fun (d : E) (x : R) => copies p C x y * A d x r v * B d x s w * D d y g
  have re : (∑ j : R × Fuel p q, ∑ x, term (e j) x) = ∑ d, ∑ x, term d x :=
    e.sum_comp (fun d => ∑ x, term d x)
  change (∑ j : R × Fuel p q, ∑ x, term (e j) x) = _
  rw [re]
  have pick (d : E) : ∑ x, term d x = term d r := by
    apply Finset.sum_eq_single_of_mem _ (Finset.mem_univ _)
    intro x _ hx
    simp [term,A,hx]
  simp_rw [pick]
  by_cases hr : r=s
  · subst s
    rw [Fintype.sum_prod_type]
    simp only [true_and, eq_self_iff_true]
    rw [← parallel_main a C hc r v w g y]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [term,A,B,D,ite_true]
    ring
  · simp [term,B,hr]

#print axioms parallel
end Readable
