import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
Joint deletion costs, note T.  This file takes scalar position estimates
as hypotheses. It counts deletions over arbitrary finite halves, retaining
the exact weights at and away from the two middle sites.
-/
namespace Orchard.Faces
open Finset
noncomputable section

def Window (d x : ℝ) : Prop := 15/4 ≤ x ∧ x ≤ d - 15/4

structure Errors (d : ℝ) (g : ℝ → ℝ) : Prop where
  bound : ∀ x, Window d x → 0 ≤ g x ∧ g x ≤ 1/2
  total : ∀ x, Window d x → g x + g (d-x) ≤ 1/2
  small : ∀ x, Window d x → 17/4 ≤ min x (d-x) → g x + g (d-x) ≤ 8/17

lemma reverse_window {d x : ℝ} (h : Window d x) : Window d (d-x) := by
  unfold Window at *
  constructor <;> linarith

/-- The 9-versus-8 terms are counted at their actual centers. -/
lemma middle_share {m : ℕ} {d a b x y : ℝ} {g : ℝ → ℝ}
    (hm : 9 ≤ m) (hg : Errors d g) (ha : Window d a) (hb : Window d b)
    (hu : x ≤ 8/17 * min a (d-a) + 169/68)
    (hv : min a (d-a) ≤ 17/4 → x ≤ 40/9)
    (hlip : y ≤ x + (b-a))
    (hleg : y ≤ b + g b) :
    m*x + ((m:ℝ)-1)*(y-b) + m*((m:ℝ)-2)*(g a + g (d-a)) -
      ((m:ℝ)-2)*g b ≤ m*((m:ℝ)-1) := by
  have mr : (9:ℝ) ≤ m := by exact_mod_cast hm
  have ax : 0 ≤ a := by linarith [ha.1]
  have gm := hg.total a ha
  have gb := hg.bound b hb
  have low : x ≤ 8/17 * a + 169/68 :=
    hu.trans (by linarith [min_le_left a (d-a)])
  have mid : m*x + ((m:ℝ)-1)*(y-b) ≤ (2*m-1)*(169/68:ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlip (by linarith : 0 ≤ (m:ℝ)-1)
    have h2 := mul_le_mul_of_nonneg_left low (by linarith : 0 ≤ 2*(m:ℝ)-1)
    nlinarith only [h1,h2,mul_le_mul_of_nonneg_right mr ax]
  by_cases e : m = 9
  · subst m
    norm_num at mid ⊢
    rcases le_total (min a (d-a)) (17/4) with h | h
    · linarith only [hv h,hleg,gm,gb.2]
    · linarith only [mid,gb.1,hg.small a ha h]
  · have h10 : 10 ≤ m := by omega
    have t : (10:ℝ) ≤ m := by exact_mod_cast h10
    have h2 : 0 ≤ (m:ℝ)-2 := by linarith
    have mp : 0 ≤ (m:ℝ) := by positivity
    nlinarith only [mid, mul_le_mul_of_nonneg_left gm (mul_nonneg mp h2),
      mul_nonneg h2 gb.1,mul_le_mul_of_nonneg_left t mp,mp]

variable {ι : Type*}

/-- Sum ordinary legs, one exact endpoint and one distinguished middle leg. -/
lemma leave_two (S : Finset ι) (c : ι → ℝ) {p i : ι} (hp : p ∈ S) (hi : i ∈ S)
    (hne : i ≠ p) {M : ℝ} (h : ∀ j ∈ S, c j ≤ M) :
    ∑ j ∈ S, c j ≤ ((S.card:ℝ)-2)*M + c p + c i := by
  classical
  have h' : ∀ j ∈ S, c j ≤ M + (if j = p then c p - M else 0) +
                                    (if j = i then c i - M else 0) := by
    intro j hj
    by_cases a : j = p
    · subst j
      simp [hne.symm]
    by_cases b : j = i
    · subst j
      simp [hne]
    simp [a,b,h j hj]
  have z := Finset.sum_le_sum h'
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      Finset.sum_ite_eq',Finset.sum_ite_eq',if_pos hp,if_pos hi] at z
  linarith

/-- One oriented half of the sites. The first array gives distances to
its own middle center, the second those to the opposite middle center. -/
structure Half (S : Finset ι) (x y : ι → ℝ) (p i : ι) (d a b : ℝ)
    (g : ℝ → ℝ) : Prop where
  pos : Window d a
  other : Window d b
  endpoint : p ∈ S
  middle : i ∈ S
  distinct : i ≠ p
  exactA : x p = a
  exactB : y p = b
  gateA : ∀ j ∈ S, x j ≤ a + g a
  gateB : ∀ j ∈ S, y j ≤ b + g b
  central : x i ≤ 8/17 * min a (d-a) + 169/68
  short : min a (d-a) ≤ 17/4 → x i ≤ 40/9
  lip : y i ≤ x i + (b-a)

lemma one_half {S : Finset ι} {x y : ι → ℝ} {p i : ι} {d a b : ℝ}
    {g : ℝ → ℝ} {m : ℕ} (hm : 9 ≤ m) (hs : S.card = m)
    (h : Half S x y p i d a b g) (hg : Errors d g) :
    m*(∑ j ∈ S, x j) + ((m:ℝ)-1)*(∑ j ∈ S, y j) ≤
    m*((m:ℝ)-1)*(a+b+1) + ((m:ℝ)-2)*m*(g b - g (d-a)) := by
  have a1 := leave_two S x h.endpoint h.middle h.distinct h.gateA
  have b1 := leave_two S y h.endpoint h.middle h.distinct h.gateB
  rw [hs,h.exactA] at a1
  rw [hs,h.exactB] at b1
  have c := middle_share hm hg h.pos h.other h.central h.short h.lip (h.gateB i h.middle)
  have u : (9:ℝ) ≤ m := by exact_mod_cast hm
  have v := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ (m:ℝ))
  have w := mul_le_mul_of_nonneg_left b1 (by linarith : 0 ≤ (m:ℝ)-1)
  linarith only [v,w,c]

/-- Summing over deleted labels gives the two different multiplicities. -/
theorem all_deletions {L R : Finset ι} {x y F : ι → ℝ} {p i q j : ι} {d a b : ℝ}
    {g : ℝ → ℝ} {m : ℕ} (hm : 9 ≤ m) (hl : L.card = m) (hr : R.card = m)
    (hg : Errors d g)
    (left : Half L x y p i d a b g)
    (right : Half R y x q j d (d-b) (d-a) g)
    (missL : ∀ t ∈ L, F t ≤ ((∑ s ∈ L, y s) + (∑ s ∈ R, y s)) - y t)
    (missR : ∀ t ∈ R, F t ≤ ((∑ s ∈ L, x s) + (∑ s ∈ R, x s)) - x t) :
    (∑ t ∈ L, F t) + (∑ t ∈ R, F t) ≤ 2*m*((m:ℝ)-1)*(d+1) := by
  have l := Finset.sum_le_sum missL
  have r := Finset.sum_le_sum missR
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hl] at l
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hr] at r
  have ll := one_half hm hl left hg
  have rr := one_half hm hr right hg
  rw [sub_sub_cancel] at rr
  linarith only [ll,rr,l,r]

end
end Orchard.Faces
