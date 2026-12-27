import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Finite weight packing for note E.  A list position is a third vertex.
Equal weights in different list positions are kept distinct.  No block
is split across two groups.  Trimming surplus edges within a group is
a separate tensor operation.  The last lemmas handle aggregate losses.
-/
namespace Orchard

theorem take_load (u : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ u)
    (d : ℕ) (hd : d ≤ l.sum) :
    ∃ p r : List ℕ, l = p ++ r ∧ d ≤ p.sum ∧ p.sum ≤ d+u := by
  induction l generalizing d with
  | nil => exact ⟨[],[],rfl,hd,by simp⟩
  | cons x l ih =>
    have hx := hl x (by simp)
    by_cases h : d ≤ x
    · exact ⟨[x],l,rfl,by simpa,by simp; omega⟩
    · rw [List.sum_cons] at hd
      obtain ⟨p,r,hpr,hlo,hup⟩ :=
        ih (fun a ha => hl a (by simp [ha])) (d-x) (by omega)
      refine ⟨x :: p,r,by simp [hpr],?_,?_⟩ <;> rw [List.sum_cons] <;> omega

theorem pack_loads (m d u : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x ≤ u)
    (ht : m*(d+u) ≤ l.sum) :
    ∃ g : List (List ℕ), ∃ rest : List ℕ,
      l = g.flatten ++ rest ∧ g.length = m ∧
        ∀ p ∈ g, d ≤ p.sum ∧ p.sum ≤ d+u := by
  induction m generalizing l with
  | zero => exact ⟨[],l,by simp⟩
  | succ m ih =>
    rw [Nat.succ_mul] at ht
    obtain ⟨p,r,hpr,hlo,hup⟩ := take_load u l hl d (by omega)
    rw [hpr,List.sum_append] at ht
    have hr : ∀ x ∈ r, x ≤ u := by
      intro x hx
      exact hl x (by rw [hpr]; exact List.mem_append.mpr (.inr hx))
    obtain ⟨g,s,hs,hg,hps⟩ := ih r hr (by omega)
    refine ⟨p :: g,s,by rw [hpr,hs,List.flatten_cons,List.append_assoc],
      by simp [hg],?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hlo,hup⟩
    · exact hps q hq

theorem replicated_packing (m d u J : ℕ) (l : List ℕ)
    (hl : ∀ x ∈ l, x ≤ u) (ht : m*(d+u) ≤ J*l.sum) :
    ∃ g : List (List ℕ), ∃ rest : List ℕ,
      (List.replicate J l).flatten = g.flatten ++ rest ∧ g.length = m ∧
        ∀ p ∈ g, d ≤ p.sum ∧ p.sum ≤ d+u := by
  apply pack_loads m d u
  · intro x hx
    obtain ⟨k,hk,hx'⟩ := List.mem_flatten.mp hx
    rw [List.mem_replicate] at hk
    exact hl x (hk.2 ▸ hx')
  · simpa [List.sum_flatten, List.map_replicate, List.sum_replicate] using ht

/-- Counts are over the hash choices for one edge.  The last
hypothesis follows by summing the indicator of survival, bounding
the two bad cases by collisions and load divided by the cutoff. -/
theorem half_survive (s g c w a b : ℕ)
    (ha : 0 < a) (hc : 8*c ≤ s) (hw : b*w ≤ a*s)
    (hlost : 4*a*s ≤ 4*a*g + 4*a*c + b*w) : s ≤ 2*g := by
  have h := Nat.mul_le_mul_left a hc
  apply le_of_mul_le_mul_left _ ha
  nlinarith

open Finset
theorem choose_hash {E Ω : Type} [Fintype E] [Fintype Ω] [Nonempty Ω]
    (good : E → Ω → ℕ) (s : ℕ) (h : ∀ e, s ≤ 2*(∑ w, good e w)) :
    ∃ w, Fintype.card E * s ≤ 2*Fintype.card Ω * ∑ e, good e w := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset E)) (fun e _ => h e)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum,Finset.sum_comm] at hsum
  obtain ⟨w,_,hw⟩ := Finset.exists_le_of_sum_le
    (s := (Finset.univ : Finset Ω)) (f := fun _ => Fintype.card E * s)
    (g := fun w => 2*Fintype.card Ω * ∑ e, good e w)
    Finset.univ_nonempty (by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum]
      exact (Nat.mul_le_mul_left (Fintype.card Ω) hsum).trans_eq (by ring))
  exact ⟨w,hw⟩

theorem integer_entropy_tests :
    (5^5:ℕ)^20 > (2^2*3^3)^20*2^(19*5) ∧
    (5^5:ℕ)^20 > (1^1*4^4)^20*2^(14*5) ∧
    (200^200:ℕ) < (73^73*127^127)*2^190 ∧
    (200^200:ℕ) < (54^54*146^146)*2^170 ∧
    (3^3:ℕ)^20 > (1^1*2^2)^20*2^55 ∧
    (3^3:ℕ)^20 < (1^1*2^2)^20*2^57 := by decide

end Orchard
