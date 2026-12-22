import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

/-!
Finite counting lemmas for the two-sided section argument.
All sizes are natural numbers. The unit u is 16^(n-1).
No instance-specific assumptions are introduced as constants.
-/
namespace Orchard
open Finset

theorem capacity_gap {u h : ℕ} (hu : 0 < u)
    (hcost : 2 * (u*u) ≤ h * (16*u)) :
    16*u + (16*u+127)/128 ≤ 16*u + h := by
  have hh : 2*u ≤ h*16 :=
    Nat.le_of_mul_le_mul_right (by simpa only [mul_assoc] using hcost) hu
  have hh' : (16*u+127)/128 ≤ h := by
    rw [Nat.div_le_iff_le_mul (by decide)]
    omega
  exact Nat.add_le_add_left hh' _

/-- Every actual core is allocated once. Each tail must be charged twice.
    The three local estimates give a global gap without a regularity
    assumption on the partition. -/
theorem count_sections {G R : Type*} [Fintype G] [Fintype R]
    (u : ℕ) (hu : 0 < u) (tails : Fintype.card R = u*u)
    (c : G → ℕ) (fee : G → R → ℕ)
    (coverage : ∑ g, c g = (16*u)*(16*u))
    (each : ∀ w, 2 ≤ ∑ g, fee g w)
    (budget : ∀ g, c g + ∑ w, fee g w ≤ 16*u) :
    16*u + (16*u+127)/128 ≤ Fintype.card G := by
  have total : 2*(u*u) ≤ ∑ w, ∑ g, fee g w := by
    calc
      _ = ∑ _w : R, (2 : ℕ) := by simp [tails, mul_comm]
      _ ≤ _ := sum_le_sum (fun w _ => each w)
  rw [sum_comm] at total
  have bound := sum_le_sum (s := univ) (fun g _ => budget g)
  rw [sum_add_distrib, coverage, sum_const, card_univ, smul_eq_mul] at bound
  have combined : (16*u)*(16*u) + 2*(u*u) ≤ Fintype.card G * (16*u) :=
    (Nat.add_le_add_left total _).trans bound
  have hm : 0 < 16*u := by positivity
  have base : 16*u ≤ Fintype.card G :=
    Nat.le_of_mul_le_mul_right ((Nat.le_add_right _ _).trans combined) hm
  obtain ⟨h, e⟩ := Nat.exists_eq_add_of_le base
  rw [e, add_mul] at combined
  rw [e]
  exact capacity_gap hu (Nat.le_of_add_le_add_left combined)

/-- A perfect local assignment is impossible even if one test is missing
    or one core point is repeated. Counts of omissions can be clipped at two. -/
theorem section_two {G : Type*} [Fintype G] (holes tests : G → ℕ)
    (exclude : (∑ g, holes g) ≤ 1 → (∑ g, tests g) ≤ 1 → False) :
    2 ≤ ∑ g, (holes g + min 2 (tests g)) := by
  by_contra! h
  rw [sum_add_distrib] at h
  have ht : ∀ g, tests g < 2 := by
    intro g
    have part := single_le_sum (f := fun g => min 2 (tests g))
      (fun _ _ => Nat.zero_le _) (mem_univ g)
    change min 2 (tests g) ≤ ∑ x, min 2 (tests x) at part
    omega
  have e : (∑ g, min 2 (tests g)) = ∑ g, tests g :=
    sum_congr rfl fun g _ => min_eq_right (ht g).le
  rw [e] at h
  exact exclude (by omega) (by omega)

theorem small_fees {R : Type*} [Fintype R] (t : R → ℕ) (d : ℕ)
    (limit : (∑ w, t w) ≤ d ∨ 2 * #{w | t w ≠ 0} ≤ d) :
    (∑ w, min 2 (t w)) ≤ d := by
  rcases limit with a | a
  · exact (sum_le_sum (fun w _ => min_le_right 2 (t w))).trans a
  · calc
      _ ≤ ∑ w, (if t w ≠ 0 then 2 else (0 : ℕ)) := by
        apply sum_le_sum
        intro w _
        split <;> omega
      _ = 2 * #{w | t w ≠ 0} := by rw [← sum_filter]; simp [mul_comm]
      _ ≤ _ := a

/-- The sparse case uses the tail affine span S, its radical K, and
    the number z of distinct test heads. The two rank tests are conditional. -/
theorem sparse_numeric {u c S K z : ℕ} (hu : 0 < u)
    (small : c ≤ 8*u) (spectrum : S ≤ 4*u ∨ S = 8*u ∨ 16*u ≤ S)
    (orth : S*K ≤ u*u) (heads : z ≤ 100)
    (rank : S = 8*u → z ≤ 64 ∨ 128*K ≤ S) :
    z*K + c ≤ 16*u ∨ 2*S+c ≤ 16*u := by
  rcases spectrum with h|h|h
  · right; omega
  · left
    rcases rank h with a|a
    · have q : 8*K ≤ u := by
        apply Nat.le_of_mul_le_mul_left _ hu
        subst S
        nlinarith
      have e := Nat.mul_le_mul_right K a
      omega
    · have e := Nat.mul_le_mul_right K heads
      omega
  · left
    have q : 16*K ≤ u := by
      apply Nat.le_of_mul_le_mul_left _ hu
      have b := Nat.mul_le_mul_right K h
      nlinarith
    have e := Nat.mul_le_mul_right K heads
    omega
end Orchard
