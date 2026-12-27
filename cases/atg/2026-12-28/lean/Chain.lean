import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Cost comparison in L, Lemma 3. A row records the start and end
potentials for each letter of one layer. The input bounds are obtained
from predecessor maxima in a graph without isolated vertices. -/
open Finset
noncomputable section
namespace Orchard.Path

variable {α β : Type} [Fintype α] [Fintype β]

def Extrema (f : α → ℝ) (a b : ℝ) : Prop :=
  (∀ v, a ≤ f v ∧ f v ≤ b) ∧ (∃ v, f v = a) ∧ (∃ v, f v = b)

lemma extrema_exists [Nonempty α] (f : α → ℝ) : ∃ a b, Extrema f a b := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ f univ_nonempty
  exact ⟨f i,f j,fun v => ⟨hi v (mem_univ _),hj v (mem_univ _)⟩,⟨i,rfl⟩,j,rfl⟩

omit [Fintype β] in
lemma predecessor_max (g : α → β → Prop) (f : α → ℝ) {a b : ℝ}
    (h : Extrema f a b) (hin : ∀ y, ∃ x, g x y) (hout : ∀ x, ∃ y, g x y) :
    ∃ S : β → ℝ, (∀ x y, g x y → f x ≤ S y) ∧
      (∀ y, ∃ x, g x y ∧ f x = S y) ∧
      (∀ y, a ≤ S y ∧ S y ≤ b) ∧ (∃ y, S y = b) := by
  classical
  have hmax (y : β) : ∃ x : α, g x y ∧ ∀ x', g x' y → f x' ≤ f x := by
    let s := univ.filter (fun x => g x y)
    obtain ⟨i,hi⟩ := hin y
    have hne : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨j,hj,hj'⟩ := exists_max_image s f hne
    exact ⟨j,(mem_filter.mp hj).2,fun x' hx => hj' x' (mem_filter.mpr ⟨mem_univ _,hx⟩)⟩
  obtain ⟨w,hw⟩ := Classical.axiomOfChoice hmax
  refine ⟨fun y => f (w y), fun x y hg => (hw y).2 x hg,
    fun y => ⟨w y,(hw y).1,rfl⟩,fun y => h.1 (w y),?_⟩
  obtain ⟨x,hx⟩ := h.2.2
  obtain ⟨y,hy⟩ := hout x
  exact ⟨y, le_antisymm (h.1 _).2 (hx ▸ (hw y).2 x hy)⟩

-- Exponential of minus the vertex cost, with any nonnegative rate u.
def term (u s t : ℝ) := Real.exp (u*(s-t))

lemma cross (u a b s t : ℝ) (hu : 0 ≤ u) (hs : a ≤ s) (ht : t ≤ b) :
    term u a t + term u s b - term u a b ≤ term u s t := by
  let p := Real.exp (u*s)
  let q := Real.exp (u*a)
  let r := Real.exp (u*(-t))
  let z := Real.exp (u*(-b))
  have hp : q ≤ p := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs hu)
  have hr : z ≤ r := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg ht) hu)
  have he (w v : ℝ) : term u w v = Real.exp (u*w) * Real.exp (u*(-v)) := by
    unfold term
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [he]
  change q*r + p*z - q*z ≤ p*r
  linarith [mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr)]

def finish [DecidableEq α] (x : α) (c d : ℝ) (v : α) := if v=x then c else d
def start [DecidableEq α] (y : α) (a b : ℝ) (v : α) := if v=y then b else a

omit [Fintype α] in
lemma split_term [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (a b c d u : ℝ) (v : α) :
    term u (start y a b v) (finish x c d v) =
      term u a d + (if v=x then term u a c - term u a d else 0) +
                   (if v=y then term u b d - term u a d else 0) := by
  by_cases hx : v=x
  · subst v
    simp [start,finish,hxy]
  by_cases hy : v=y
  · subst v
    simp [start,finish,hx]
  simp [start,finish,hx,hy]

/-- No separation is required of the original extrema. The two nonnegative
excess terms may reach their maxima at exactly the same original letter. -/
theorem layer_sum [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (a b c d u : ℝ) (hu : 0 ≤ u) (S T : α → ℝ)
    (hs : ∀ i, a ≤ S i) (hb : ∃ i, S i = b)
    (ht : ∀ i, T i ≤ d) (hc : ∃ i, T i = c) :
    ∑ i, term u (start y a b i) (finish x c d i) ≤ ∑ i, term u (S i) (T i) := by
  have he (i : α) : 0 ≤ term u a (T i) - term u a d :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_left (ht i) a) hu))
  have hf (i : α) : 0 ≤ term u (S i) d - term u a d :=
    sub_nonneg.mpr (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (hs i) d) hu))
  obtain ⟨v,hv⟩ := hc
  obtain ⟨w,hw⟩ := hb
  have hp := single_le_sum (f:=fun i => term u a (T i) - term u a d)
      (fun i _ => he i) (mem_univ v)
  have hq := single_le_sum (f:=fun i => term u (S i) d - term u a d)
      (fun i _ => hf i) (mem_univ w)
  dsimp only at hp hq
  rw [hv] at hp
  rw [hw] at hq
  have hstep (i : α) :
      term u a d + (term u a (T i) - term u a d) +
                   (term u (S i) d - term u a d) ≤ term u (S i) (T i) := by
    linarith [cross u a d (S i) (T i) hu (hs i) (ht i)]
  refine le_trans ?_ (sum_le_sum (s:=univ) (fun i _ => hstep i))
  simp only [split_term x y hxy, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  exact add_le_add (add_le_add le_rfl hp) hq

def cost (u w : ℝ) (S T : α → ℝ) :=
  w*Real.log (∑ i, term u (S i) (T i))

theorem layer_cost [DecidableEq α] (x y : α) (hxy : x ≠ y)
    (a b c d u w : ℝ) (hu : 0 ≤ u) (hw : 0 ≤ w) (S T : α → ℝ)
    (hs : ∀ i, a ≤ S i) (hb : ∃ i, S i = b)
    (ht : ∀ i, T i ≤ d) (hc : ∃ i, T i = c) :
    cost u w (start y a b) (finish x c d) ≤ cost u w S T := by
  haveI : Nonempty α := ⟨x⟩
  exact mul_le_mul_of_nonneg_left (Real.log_le_log
    (sum_pos (fun i _ => Real.exp_pos _) univ_nonempty)
    (layer_sum x y hxy a b c d u hu S T hs hb ht hc)) hw

omit [Fintype α] [Fintype β] in
lemma legal_step [DecidableEq α] [DecidableEq β]
    (x v : α) (y w : β) (a b : ℝ) (hab : a ≤ b) (h : v=x ∨ w=y) :
    finish x a b v ≤ start y a b w := by
  rcases h with (rfl|rfl)
  · by_cases h' : w=y <;> simp [finish,start,h',hab]
  · by_cases h' : v=x <;> simp [finish,start,h',hab]
/-- One transition from an arbitrary, fully supported adjacency to the
two marked letters. T is the actual maximal prefix cost in each new
vertex. The first layer can use a single dummy predecessor of cost zero. -/
theorem replacement [Nonempty β] [DecidableEq α] [DecidableEq β]
    (g : α → β → Prop) (f : α → ℝ) (vCost : β → ℝ)
    (x : α) (x' y' : β) (hne : x' ≠ y') {a b u w : ℝ}
    (h : Extrema f a b) (hin : ∀ y, ∃ v, g v y) (hout : ∀ v, ∃ y, g v y)
    (hu : 0 ≤ u) (hw : 0 ≤ w) :
    ∃ (S T : β → ℝ) (c d : ℝ),
       (∀ v y, g v y → f v + vCost y ≤ T y) ∧
       (∀ y, ∃ v, g v y ∧ f v + vCost y = T y) ∧
       (∀ y, T y - S y = vCost y) ∧ Extrema T c d ∧
       (∀ v y, v=x ∨ y=y' → finish x a b v ≤ start y' a b y) ∧
       (∀ y, finish x' c d y ≤ d) ∧
       cost u w (start y' a b) (finish x' c d) ≤ cost u w S T := by
  obtain ⟨S,h1,h2,h3,h4⟩ := predecessor_max g f h hin hout
  let T := fun y => S y + vCost y
  obtain ⟨c,d,ht⟩ := extrema_exists T
  obtain ⟨i,hi⟩ := h.2.1
  have hab : a ≤ b := hi ▸ (h.1 i).2
  refine ⟨S,T,c,d,fun v y hg => add_le_add (h1 v y hg) (le_refl (vCost y)),?_,?_,ht,
    fun v y => legal_step x v y' y a b hab,?_,?_⟩
  · intro y
    obtain ⟨v,hv,hf⟩ := h2 y
    exact ⟨v,hv,congrArg (fun r => r + vCost y) hf⟩
  · intro y
    exact add_sub_cancel_left _ _
  · intro y
    obtain ⟨j,hj⟩ := ht.2.1
    have hcd : c ≤ d := hj ▸ (ht.1 j).2
    by_cases e : y=x' <;> simp [finish,e,hcd]
  · exact layer_cost x' y' hne a b c d u w hu hw S T (fun y => (h3 y).1)
      h4 (fun y => (ht.1 y).2) ht.2.1

/-- E(i+1) is the selected end at layer i, S(i) its start, with
E(0)=0. The other two terms are the layer contributions in (8). -/
theorem path_total (E S newFee oldFee : ℕ → ℝ) (n : ℕ) (b : ℝ)
    (hz : E 0 = 0) (hf : E n ≤ b)
    (chain : ∀ i < n, E i ≤ S i) (fees : ∀ i < n, newFee i ≤ oldFee i) :
    (∑ i ∈ range n, (E (i+1) - S i)) + (∑ i ∈ range n, newFee i) ≤
      b + ∑ i ∈ range n, oldFee i := by
  have teles (k : ℕ) : k ≤ n → (∑ i ∈ range k, (E (i+1) - S i)) ≤ E k := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      intro hk
      rw [sum_range_succ]
      have hj : k < n := hk
      linarith [ih hj.le, chain k hj]
  exact add_le_add ((teles n le_rfl).trans hf)
    (sum_le_sum (fun i hi => fees i (mem_range.mp hi)))

end Orchard.Path
