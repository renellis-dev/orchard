import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
Projection (5) of note O. First translate the entire residue sum,
then verify that the shift exists for each of the allowed moduli.
The final combination of four projections assumes the equation
on their lengths, without invoking a theorem on primes.
-/
open Finset
namespace Orchard.Residues

variable {m : ℕ} [NeZero m]

def kernel (m : ℕ) [NeZero m] (A B : ℤ) : ℤ :=
  ∑ j : ZMod m,
    ((if (A : ZMod m) + j * B = 0 then (1:ℤ) else 0)
    -(if (A : ZMod m) + j * B = ((m/2 : ℕ) : ZMod m) then (1:ℤ) else 0))

lemma translate {A B : ℤ} (u : ZMod m) (hu : u * B = ((m/2 : ℕ) : ZMod m)) :
    kernel m A B = 0 := by
  unfold kernel
  rw [Finset.sum_sub_distrib,sub_eq_zero]
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ ?_
  intro j
  change (if (A : ZMod m) + j * B = 0 then (1:ℤ) else 0) =
         (if (A : ZMod m) + (u+j)*B = ((m/2 : ℕ) : ZMod m) then (1:ℤ) else 0)
  rw [add_mul,hu,add_comm ((m/2 : ℕ) : ZMod m),← add_assoc]
  simp only [add_eq_right]

omit [NeZero m] in
lemma shift {B : ℤ} (hd : Int.gcd B (m:ℤ) ∣ m/2) :
    ∃ u : ZMod m, u * B = ((m/2 : ℕ) : ZMod m) := by
  obtain ⟨k,hk⟩ := hd
  have h : (((Int.gcd B (m:ℤ)):ℕ) : ZMod m) =
       (B : ZMod m) * (Int.gcdA B (m:ℤ) : ZMod m) := by
    have hz := congrArg (fun x : ℤ => (x : ZMod m)) (Int.gcd_eq_gcd_ab B (m:ℤ))
    simpa [ZMod.natCast_self] using hz
  refine ⟨(Int.gcdA B (m:ℤ) : ZMod m) * k,?_⟩
  rw [hk,Nat.cast_mul,h]
  ring

omit [NeZero m] in
lemma divides_half {B : ℤ} (hB : B ≠ 0) (hsmall : B.natAbs < m)
    (hm : Nat.Prime m ∨ ∃ r : ℕ, m = 2^(r+1)) :
    Int.gcd B (m:ℤ) ∣ m/2 := by
  have hd : Int.gcd B (m:ℤ) ∣ m :=
    Int.natCast_dvd_natCast.mp Int.gcd_dvd_right
  have he : Int.gcd B (m:ℤ) ≠ m := by
    intro he
    have hh : ((Int.gcd B (m:ℤ)):ℤ) ∣ B := Int.gcd_dvd_left
    rw [he] at hh
    exact hB (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hh (by simpa using hsmall))
  rcases hm with h|⟨r,rfl⟩
  · rw [(h.eq_one_or_self_of_dvd _ hd).resolve_right he]
    exact one_dvd _
  · obtain ⟨j,hj,heq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    have hne : j ≠ r+1 := fun e => he (heq.trans (by rw [e]))
    rw [heq, pow_succ 2 r, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    exact Nat.pow_dvd_pow _ (by omega)
lemma horizontal {A : ℤ} (ha : A.natAbs < m/2) :
    kernel m A 0 = if A=0 then (m:ℤ) else 0 := by
  have h₁ : (A:ZMod m) ≠ ((m/2:ℕ):ZMod m) := by
    intro he
    have hh : (A:ZMod m) = (((m/2:ℕ):ℤ):ZMod m) := by simpa only [Int.cast_natCast] using he
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hh
    have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  have h₂ : (A:ZMod m)=0 ↔ A=0 := by
    constructor
    · intro he
      have hh : ((0:ℤ):ZMod m) = (A:ZMod m) := by simpa using he.symm
      have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hh
      have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
      omega
    · intro he; simp [he]
  by_cases h : A = 0
  · simp [kernel,h₁,h₂,h,ZMod.card,show (0:ZMod m) ≠ ((m/2:ℕ):ZMod m) by simpa [h] using h₁]
  · simp [kernel,h₁,h₂,h]

theorem projection {A B : ℤ} (ha : A.natAbs < m/2) (hb : B.natAbs < m)
    (hm : Nat.Prime m ∨ ∃ r : ℕ, m = 2^(r+1)) :
    kernel m A B = (m:ℤ) * (if A=0 ∧ B=0 then 1 else 0) := by
  by_cases hB : B=0
  · subst B
    rw [horizontal ha]
    split <;> simp_all
  · obtain ⟨u,hu⟩ := shift (divides_half hB hb hm)
    rw [translate u hu]
    simp [hB]
/-- Once the three primes have been chosen, this is the required
integer-valued projector with no division. -/
theorem four_moduli {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {A B : ℤ} (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (pm : ∃ r : ℕ, m = 2^(r+1)) (hs : a+b+c=m+1)
    (h₁ : A.natAbs < a/2) (h₂ : A.natAbs < b/2)
    (h₃ : A.natAbs < c/2) (h₄ : A.natAbs < m/2)
    (k₁ : B.natAbs < a) (k₂ : B.natAbs < b)
    (k₃ : B.natAbs < c) (k₄ : B.natAbs < m) :
    kernel a A B + kernel b A B + kernel c A B - kernel m A B =
      if A=0 ∧ B=0 then 1 else 0 := by
  rw [projection h₁ k₁ (Or.inl pa), projection h₂ k₂ (Or.inl pb),
    projection h₃ k₃ (Or.inl pc),projection h₄ k₄ (Or.inr pm)]
  have he : (a:ℤ)+b+c=(m:ℤ)+1 := by omega
  rw [← add_mul,← add_mul,← sub_mul,he,add_sub_cancel_left,one_mul]
end Orchard.Residues
