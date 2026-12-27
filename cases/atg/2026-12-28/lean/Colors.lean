import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite coloring step for the two successive shared-leg separations
in note Q. The witness keeps both coordinate decoders on the same half
of the original rows. No independence of the two bad sets is required. -/
namespace Orchard.Colors
open Finset
noncomputable section

variable {A B R G : Type} [DecidableEq B] [Fintype B]
  [Fintype G] [AddCommGroup G] [DecidableEq G]

def hit (b c : B) (f : B → G) : ℕ := if f b = f c then 1 else 0

/-- Double count the collisions by translating just one coordinate. -/
lemma collision_count (b c : B) (h : b ≠ c) :
    Fintype.card G * (∑ f : B → G, hit b c f) = Fintype.card (B → G) := by
  let bump : G → B → G := fun a z => if z=b then a else 0
  have h1 (a : G) :
      (∑ f : B → G, hit b c (f + bump a)) = ∑ f : B → G, hit b c f :=
    Equiv.sum_comp (Equiv.addRight (bump a)) (hit b c)
  have h2 (f : B → G) : (∑ a : G, hit b c (f + bump a)) = 1 := by
    have h3 (a : G) : f b + a = f c ↔ a = f c - f b := by
      rw [eq_sub_iff_add_eq,add_comm]
    simp [hit,bump,h.symm,h3]
  calc
    _ = ∑ _a : G, ∑ f : B → G, hit b c f := by simp
    _ = ∑ a : G, ∑ f : B → G, hit b c (f+bump a) :=
        sum_congr rfl (fun a _ => (h1 a).symm)
    _ = _ := by rw [sum_comm]; simp [h2]

variable [Fintype R] [DecidableEq R] [DecidableEq A]

def others (y : R → A) (r : R) : Finset R :=
  univ.filter (fun s => y s = y r ∧ s ≠ r)

def cost (y : R → A) (z : R → B) (f : B → G) (r : R) : ℕ :=
    ∑ s ∈ others y r, hit (z r) (z s) f

/-- Counting uses the full row set and the actual letter alphabets. -/
lemma cost_sum (y : R → A) (z : R → B)
    (sep : ∀ r s, y r = y s → z r = z s → r = s) (r : R) :
    Fintype.card G * (∑ f : B → G, cost y z f r) =
       (others y r).card * Fintype.card (B → G) := by
  unfold cost
  rw [sum_comm,mul_sum]
  calc
    _ = ∑ _s ∈ others y r, Fintype.card (B → G) := by
      refine sum_congr rfl (fun s hs => collision_count _ _ ?_)
      obtain ⟨hy,hn⟩ := (mem_filter.mp hs).2
      exact fun he => hn (sep s r hy he.symm)
    _ = _ := by simp
lemma good_coloring (y : R → A) (z : R → B)
    (sep : ∀ r s, y r = y s → z r = z s → r = s)
    (hdeg : ∀ r, 4*(others y r).card ≤ Fintype.card G) :
    ∃ (f : B → G) (bad : Finset R), 4*bad.card ≤ Fintype.card R ∧
      ∀ r, r ∉ bad → ∀ s, y r = y s → f (z r) = f (z s) → r=s := by
  have hp : 0 < Fintype.card G := Fintype.card_pos
  have hf (r : R) : 4*(∑ f : B → G, cost y z f r) ≤ Fintype.card (B → G) := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_left_comm, cost_sum y z sep,← mul_assoc]
    exact Nat.mul_le_mul_right _ (hdeg r)
  have hc : (∑ f : B → G, 4 * ∑ r, cost y z f r) ≤
      ∑ _f : B → G, Fintype.card R := by
    rw [← mul_sum,sum_comm,mul_sum]
    refine (sum_le_sum (s:=univ) (fun r _ => hf r)).trans ?_
    simp [mul_comm]
  obtain ⟨f,_,hcard⟩ := exists_le_of_sum_le univ_nonempty hc
  refine ⟨f,univ.filter (fun r => cost y z f r ≠ 0),?_,?_⟩
  · rw [card_filter]
    apply le_trans _ hcard
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro r _
    split
    · exact Nat.pos_of_ne_zero (by assumption)
    · exact Nat.zero_le _
  · intro r hr s he eq
    simp only [mem_filter, mem_univ,true_and,not_not] at hr
    by_contra h
    have hmem : s ∈ others y r := mem_filter.mpr ⟨mem_univ _,he.symm,Ne.symm h⟩
    have hc' : hit (z r) (z s) f ≤ cost y z f r := single_le_sum
         (f:=fun j => hit (z r) (z j) f) (fun _ _ => Nat.zero_le _) hmem
    simp [hit,eq,hr] at hc'
/-- Q, Lemma 3, combinatorial part. Each leaf recognizes an original
row from its own letter and the newly copied color of the other leaf. -/
theorem two_decoders [Fintype A] (y : R → A) (z : R → B)
    (sep : ∀ r s, y r = y s → z r = z s → r = s)
    (d e : ℕ) (hd : 0 < d) (he : 0 < e)
    (hy : ∀ r, (univ.filter (fun u => y u = y r)).card ≤ d)
    (hz : ∀ r, (univ.filter (fun u => z u = z r)).card ≤ e) :
    ∃ (f : B → ZMod (4*d)) (g : A → ZMod (4*e)) (keep : Finset R),
      Fintype.card R ≤ 2*keep.card ∧
      (∀ r ∈ keep, ∀ s, y r = y s → f (z r) = f (z s) → r=s) ∧
      (∀ r ∈ keep, ∀ s, z r = z s → g (y r) = g (y s) → r=s) := by
  haveI : NeZero (4*d) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) hd)⟩
  haveI : NeZero (4*e) := ⟨Nat.ne_of_gt (Nat.mul_pos (by decide) he)⟩
  have hY (r : R) : 4*(others y r).card ≤ Fintype.card (ZMod (4*d)) := by
    rw [ZMod.card]
    refine Nat.mul_le_mul_left _ ((card_le_card ?_).trans (hy r))
    exact fun _ hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩
  have hZ (r : R) : 4*(others z r).card ≤ Fintype.card (ZMod (4*e)) := by
    rw [ZMod.card]
    refine Nat.mul_le_mul_left _ ((card_le_card ?_).trans (hz r))
    exact fun _ hu => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.1⟩
  obtain ⟨f,T,ht,hf⟩ := good_coloring y z sep hY
  obtain ⟨g,U,hu,hg⟩ := good_coloring z y (fun r s h k => sep r s k h) hZ
  refine ⟨f,g,univ \ (T ∪ U),?_,?_,?_⟩
  · have HC := card_sdiff_add_card_eq_card (subset_univ (T ∪ U))
    rw [card_univ] at HC
    have htu := card_union_le T U
    omega
  · exact fun r hr => hf r (fun h => (mem_sdiff.mp hr).2 (mem_union_left U h))
  · exact fun r hr => hg r (fun h => (mem_sdiff.mp hr).2 (mem_union_right T h))

end
end Orchard.Colors
