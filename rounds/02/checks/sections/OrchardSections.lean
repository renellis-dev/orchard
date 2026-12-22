import Count
import Defect
import Tails
import Sparse
/-!
The geometry-to-counting interface for 100 tests per tail.
The final theorem takes explicit hypotheses, not a graph description.
The geometric exclusions and class availability must still be supplied.
-/
namespace Orchard
open Finset

/-- a,b,c count active single classes of polar ranks 0,2,4.
    e is the sum of the two binary class capacities in units of u. -/
theorem middle_cap {a b c e : ℕ}
    (low : a ≤ 1 ∧ b ≤ 2 ∧ (0 < a → b = 0))
    (high : c ≤ 2)
    (binary : 0 < e → a = 0 ∧ c = 0 ∧ e ≤ 5 ∧ (0 < b → e ≤ 2)) :
    4*a + 2*b + c + e ≤ if c+e = 0 then 4 else 6 := by
  split <;> omega

def sparseCase {R : Type*} [Fintype R] (u q : ℕ) (t : R → ℕ) : Prop :=
  ∃ S K z : ℕ,
    (S ≤ 4*u ∨ S = 8*u ∨ 16*u ≤ S) ∧ S*K ≤ u*u ∧ z ≤ 100 ∧
    (S = 8*u → z ≤ 64 ∨ 128*K ≤ S) ∧
    (∑ x, t x) ≤ z*K ∧ #{x | t x ≠ 0} ≤ S ∧ q ≤ 8*u

def middleCase {R : Type*} [Fintype R] (u q : ℕ) (t : R → ℕ) : Prop :=
  q ≤ 12*u ∧ (#{x | t x ≠ 0} ≤ 2*u ∨
    ∃ a b c e : ℕ,
    (a ≤ 1 ∧ b ≤ 2 ∧ (0 < a → b = 0)) ∧ c ≤ 2 ∧
    (0 < e → a = 0 ∧ c = 0 ∧ e ≤ 5 ∧ (0 < b → e ≤ 2)) ∧
    (0 < c + e → q ≤ 10*u) ∧ (∑ x, t x) ≤ (4*a + 2*b + c + e)*u)

theorem middle_fees {R : Type*} [Fintype R] {u q : ℕ} {t : R → ℕ}
    (h : middleCase u q t) :
    (∑ x, t x) ≤ 16*u - q ∨ 2*#{x | t x ≠ 0} ≤ 16*u - q := by
  obtain ⟨small, short|long⟩ := h
  · right; omega
  · obtain ⟨a,b,c,e,lo,hi,bin,d,tot⟩ := long
    have charge := tot.trans (Nat.mul_le_mul_right u (middle_cap lo hi bin))
    left
    split at charge <;> omega

/-- Recorded holes for retained planes, omitted tests for discarded ones.
    A zero-penalty pair cannot be assumed to point to the same group. -/
theorem assemble {G R : Type*} [Fintype G] [Fintype R]
    (u : ℕ) (hu : 0 < u) (tails : Fintype.card R = u*u)
    (c : G → ℕ) (lost missed : G → R → ℕ)
    (coverage : ∑ g, c g = (16*u)*(16*u))
    (localExclusion : ∀ x, (∑ g, lost g x) ≤ 1 → (∑ g, missed g x) ≤ 1 → False)
    (groups : ∀ g, ((∑ x, lost g x) + c g = 16*u ∧ (∀ x, missed g x = 0)) ∨
      ((∀ x, lost g x = 0) ∧ (sparseCase u (c g) (missed g) ∨
       middleCase u (c g) (missed g)))) :
    16*u + (16*u+127)/128 ≤ Fintype.card G := by
  apply count_sections u hu tails c (fun g x => lost g x + min 2 (missed g x)) coverage
  · exact fun w => section_two _ _ (localExclusion w)
  intro g
  rcases groups g with ⟨full,used⟩|⟨unused,caseg⟩
  · simp [used]; omega
  simp only [unused,zero_add]
  have limits : c g ≤ 16*u ∧
      ((∑ x, missed g x) ≤ 16*u - c g ∨
        2*#{x | missed g x ≠ 0} ≤ 16*u - c g) := by
    rcases caseg with h|h
    · obtain ⟨S,K,z,sz,orth,heads,rk,m,n,small⟩ := h
      have cost := sparse_numeric hu small sz orth heads rk
      omega
    · exact ⟨by have := h.1; omega, middle_fees h⟩
  have bound := small_fees (missed g) _ limits.2
  omega
end Orchard
