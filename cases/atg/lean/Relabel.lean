import Rate
import Mathlib.Data.Nat.Choose.Sum

open Finset
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Relabelled
open Readable

abbrev Letter := Fin 4
abbrev Term := Fin 3
abbrev Alphabet (m : ℕ) := Words m Letter
abbrev Labels (m : ℕ) := Words m Term
def bits (i : Letter) (b : Fin 2) : Bit :=
  if i.val.testBit b.val then 1 else 0

def letterWeight (x y : Letter) := copies 2 (eto (-1)) (bits x) (bits y)

def perm : Term → Letter → Letter := ![![0,1,2,3],![0,3,1,2],![0,2,3,1]]
def rev (x : Letter) : Letter := ⟨3-x.val,by omega⟩
def p (t : Term) (x : Letter) := rev (perm t x)
def r (_ : Term) := rev
-- Actual numerator data. Both denominators are two.
def u : Term → Letter → ℤ := ![![2,1,2,2],![-2,-1,2,-2],![2,2,-2,2]]
def v : Term → Letter → ℤ := ![![2,-2,4,2],![2,-2,4,-2],![2,2,2,-2]]

lemma ip : ∀ t x y, p t x = p t y → x=y := by decide +kernel
lemma ir : ∀ t x y, r t x = r t y → x=y := by decide +kernel
lemma weights : ∀ t x, u t x ≠ 0 ∧ |u t x| ≤ 4 ∧ v t x ≠ 0 ∧ |v t x| ≤ 4 := by
  decide +kernel

lemma block : ∀ x y, (∑ t : Term,
    letterWeight (p t x) (r t y) * ((u t x : ℚ)/2) * ((v t y : ℚ)/2)) = 1 := by
  simp only [letterWeight,copies,Fin.prod_univ_two,Fin.sum_univ_three]
  decide +kernel

variable {m : ℕ}
def extend (f : Term → Letter → Letter) (t : Labels m) (x : Alphabet m) :
    Alphabet m := fun i => f (t i) (x i)

lemma bij (f : Term → Letter → Letter) (h : ∀ t x y, f t x = f t y → x=y)
    (t : Labels m) : Function.Bijective (extend f t) :=
  Finite.injective_iff_bijective.mp (fun x y e => funext (fun i =>
    h (t i) (x i) (y i) (congrFun e i)))

def multiplier (a : Term → Letter → ℤ) (t : Labels m) (x : Alphabet m) : ℚ :=
  ∏ i, ((a (t i) (x i) : ℚ) / 2)

def bounded (m : ℕ) (a : ℚ) : Prop :=
  ∃ z : ℤ, z ≠ 0 ∧ |z| ≤ 4^m ∧ a = (z:ℚ) / 2^m

lemma bound (a : Term → Letter → ℤ) (h : ∀ t x, a t x ≠ 0 ∧ |a t x| ≤ 4)
    (t : Labels m) (x : Alphabet m) : bounded m (multiplier a t x) := by
  refine ⟨∏ i, a (t i) (x i), Finset.prod_ne_zero_iff.mpr (fun i _ => (h _ _).1), ?_, ?_⟩
  · rw [Finset.abs_prod]
    have h' : ∏ i, |a (t i) (x i)| ≤ ∏ _ : Fin m, (4:ℤ) :=
      Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => (h _ _).2)
    simpa using h'
  · simp [multiplier, Finset.prod_div_distrib]

/-- Apply the same inverse permutation at both members of a pair, and
a nonzero dyadic scale at just one member. Includes off-diagonal outputs. -/
def entry (C : Alphabet m → Alphabet m → ℚ)
    (x x' y y' : Alphabet m) : ℚ :=
  if x=x' ∧ y=y' then C x y else 0

theorem exact_all (m : ℕ) :
    ∃ (P R : Labels m → Alphabet m → Alphabet m)
      (U V : Labels m → Alphabet m → ℚ),
      (∀ t, Function.Bijective (P t) ∧ Function.Bijective (R t)) ∧
      (∀ t x, bounded m (U t x) ∧ bounded m (V t x)) ∧
      ∀ x x' y y' : Alphabet m,
        (∑ t : Labels m, entry (copies m letterWeight)
          (P t x) (P t x') (R t y) (R t y') * U t x * V t y)
        = if x=x' ∧ y=y' then 1 else 0 := by
  refine ⟨extend p,extend r,multiplier u,multiplier v,fun t => ⟨bij p ip t,bij r ir t⟩,
    fun t x => ⟨bound u (fun a b => ⟨(weights a b).1,(weights a b).2.1⟩) t x,
      bound v (fun a b => (weights a b).2.2) t x⟩,?_⟩
  intro x x' y y'
  have hp (t : Labels m) : extend p t x = extend p t x' ↔ x=x' := (bij p ip t).1.eq_iff
  have hr (t : Labels m) : extend r t y = extend r t y' ↔ y=y' := (bij r ir t).1.eq_iff
  simp only [entry, hp, hr]
  by_cases e : x=x' ∧ y=y'
  · simp only [if_pos e]
    have g := Fintype.prod_sum (ι:=Fin m) (κ:=fun _ => Term)
      (fun i t => letterWeight (p t (x i)) (r t (y i)) *
        ((u t (x i) : ℚ)/2) * ((v t (y i) : ℚ)/2))
    simp only [block,prod_const_one,prod_mul_distrib] at g
    exact g.symm
  · simp [e]

theorem cheaper {m : ℕ} (hm : 0 < m) :
    Fintype.card (Labels m) < ∑ j ∈ range (2*(2*m)), (2*m).choose j := by
  have small : 2*m+1 ≤ 2*(2*m) := by omega
  have e : Fintype.card (Labels m) = 3^m := by simp [Labels,Words,Term,Fintype.card_fun]
  rw [e]
  calc
    3^m < 4^m := Nat.pow_lt_pow_left (by decide) hm.ne'
    _ = 2^(2*m) := by rw [pow_mul]; norm_num
    _ = ∑ j ∈ range (2*m+1), (2*m).choose j := (Nat.sum_range_choose _).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono small)


lemma bit_inj : Function.Injective bits := by
  have h : ∀ x y : Letter, (∀ i, bits x i = bits y i) → x=y := by decide +kernel
  exact fun x y e => h x y (congrFun e)

noncomputable def toPair : Letter ≃ Bits 2 :=
  Equiv.ofBijective bits (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨bit_inj, by simp [Bits,Words,Bit,Letter,Fintype.card_fun]⟩)

noncomputable def index (m : ℕ) : (Fin m × Fin 2) ≃ Fin (2*m) :=
  Fintype.equivOfCardEq (by simp [mul_comm])

noncomputable def toLetters (m : ℕ) : Bits (2*m) ≃ Alphabet m :=
  ((index m).symm.arrowCongr (Equiv.refl Bit)).trans
    ((Equiv.curry (Fin m) (Fin 2) Bit).trans
      ((Equiv.refl (Fin m)).arrowCongr toPair.symm))

lemma original (x y : Bits (2*m)) :
    copies (2*m) (eto (-1)) x y =
    copies m letterWeight (toLetters m x) (toLetters m y) := by
  have e := (index m).prod_comp (fun i => eto (-1) (x i) (y i))
  rw [Fintype.prod_prod_type] at e
  rw [copies, ← e, copies]
  apply Finset.prod_congr rfl
  intro i _
  change _ = copies 2 (eto (-1)) (toPair (toPair.symm (fun j => x (index m (i,j)))))
    (toPair (toPair.symm (fun j => y (index m (i,j)))))
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  rfl

#print axioms original

#print axioms exact_all
#print axioms cheaper
end Relabelled
