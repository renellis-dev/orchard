import Witness

namespace Orchard.Agreement
open Finset

def d7 (x : Label → Label → ℕ) (i : Label) : ℚ := x i i
def q7 (x : Label → Label → ℕ) (i j : Label) : ℚ := if i = j then 0 else x i j

theorem row7_cast (x : Label → Label → ℕ) (i : Label) :
    (row7 x i : ℚ) = d7 x i + out (q7 x) i := by
  unfold row7 d7 out
  rw [Nat.cast_sum, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (q7 x i) (mem_univ i)]
  rw [show q7 x i i = 0 by simp [q7],zero_add]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [q7, (mem_erase.mp hj).1.symm]

theorem col7_cast (x : Label → Label → ℕ) (i : Label) :
    (col7 x i : ℚ) = d7 x i + inc (q7 x) i := by
  unfold col7 d7 inc
  rw [Nat.cast_sum, ← add_sum_erase _ _ (mem_univ i),
      ← add_sum_erase _ (fun j => q7 x j i) (mem_univ i)]
  simp only [show q7 x i i = 0 by simp [q7],zero_add]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp [q7, (mem_erase.mp hj).1]

theorem parts7 (x : Label → Label → ℕ) :
    mass (d7 x) = (diag7 x : ℚ) ∧
    mass (d7 x) + err (q7 x) = (size7 x : ℚ) ∧
    dot (d7 x) (q7 x) = (dot7 x : ℚ) := by
  constructor
  · simp [mass,d7,diag7]
  constructor
  · unfold size7 mass err
    rw [Nat.cast_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => (row7_cast x i).symm
  · unfold dot7 dot
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_mul, row7_cast, col7_cast]

theorem edits7_cast (x : Label → Label → ℕ) :
    ∑ i, max (d7 x i + out (q7 x) i - (prior53 i : ℚ)) 0 = (edits7 x : ℚ) := by
  unfold edits7
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [← row7_cast]
  rcases le_total (prior53 i) (row7 x i) with h | h
  · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))]

def fits7 (x : Label → Label → ℕ) : Prop :=
  size7 x = 3338 ∧
  62065*size7 x ≤ 100000*diag7 x ∧
  100000*diag7 x ≤ 62075*size7 x ∧
  (4344105 : ℚ)/10000000 ≤ kappa (diag7 x : ℚ) (size7 x - (diag7 x : ℚ)) (dot7 x) ∧
  kappa (diag7 x : ℚ) (size7 x - (diag7 x : ℚ)) (dot7 x) ≤ (4344115 : ℚ)/10000000

set_option maxHeartbeats 600000 in
theorem minimum53 :
    (∀ x : Label → Label → ℕ, fits7 x → 53 ≤ edits7 x) ∧
    (∃ x : Label → Label → ℕ, fits7 x ∧ edits7 x = 53) := by
  constructor
  · intro x hx
    obtain ⟨hn,hl,hu,_,hk⟩ := hx
    obtain ⟨hD,hN,hS⟩ := parts7 x
    obtain ⟨_,h1,h2⟩ := prior_checks
    by_contra! he
    have h52 : edits7 x ≤ 52 := by omega
    have ht : (edits7 x : ℚ) ≤ 52 := by exact_mod_cast h52
    rw [← edits7_cast] at ht
    have e : err (q7 x) = (size7 x : ℚ) - diag7 x := by linarith only [hD,hN]
    rw [hn] at hN hl hu
    rw [mul_comm 100000] at hl hu
    have hc := impossible52 (d:=d7 x) (q:=q7 x) (x:=fun i => (prior53 i : ℚ))
      (fun i => Nat.cast_nonneg _)
      (fun i j => by unfold q7; split; exact le_rfl; exact Nat.cast_nonneg _)
      (fun i => by dsimp only; exact_mod_cast h1 i)
      (fun i j h => by dsimp only; exact_mod_cast h2 i j h)
      ht (by simpa using hN) hD hl hu
    rw [hD,e,hS] at hc
    exact (not_lt.mpr hk) hc
  · exact ⟨tab53,⟨witness53.1,witness_printed⟩,witness53.2.2.2⟩

end Orchard.Agreement
