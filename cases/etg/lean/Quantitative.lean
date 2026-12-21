import Bouquet

/-! A scale-independent error estimate. Put x = 9d. If the unscaled loss
is at most (R/9)^2 then the error in each x coordinate is ≤ 256 R.
R > 0 below. The zero case is covered by rigid. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
namespace Orchard
variable {V : Type} {D : Dist V}

/-- The three A sites, both B sites, then two C sites and the port.
The A and B representatives come first in their classes. -/
def order : Tag → List Site
  | 0 => [0,1,4,2,3,5,6,7]
  | 1 => [0,1,4,5,6,2,3,7]
  | 2 => [0,2,3,1,4,5,6,7]
  | 3 => [0,2,4,1,3,5,6,7]
  | 4 => [0,4,5,1,6,2,3,7]
  | 5 => [0,5,6,1,4,2,3,7]
  | 6 => [1,2,3,0,4,5,6,7]
  | 7 => [1,3,4,0,2,5,6,7]
  | 8 => [1,4,6,0,5,2,3,7]
  | 9 => [1,5,6,0,4,2,3,7]
def atSite (c : Tag) (i : Site) : Site := (order c).getD i.val 0

theorem order_perm : ∀ c, (sites.map (atSite c)).Perm sites := by decide +kernel
theorem at0 : ∀ c, atSite c 0 = rep c 0 := by decide +kernel
theorem at3 : ∀ c, atSite c 3 = rep c 1 := by decide +kernel
theorem at7 : ∀ c, atSite c 7 = 7 := by decide +kernel

def takeA : List Pair := [(0,1),(0,2),(0,3),(0,4),(7,5),(7,6)]
def takeB : List Pair := [(0,1),(0,2),(3,4),(7,5),(7,6)]
def farA : List Pair := [(7,0)]
def farB : List Pair := [(0,3),(7,3)]
def refPair (c : Tag) (p : Pair) : Pair :=
  (min (atSite c p.1) (atSite c p.2),max (atSite c p.1) (atSite c p.2))
def subsetPairs (c : Tag) (l : List Pair) : Prop :=
  let u := l.map (refPair c)
  (u ++ pairs.diff u).Perm pairs

instance (c : Tag) (l : List Pair) : Decidable (subsetPairs c l) := by
  unfold subsetPairs; infer_instance

theorem four_subsets : ∀ c, subsetPairs c takeA ∧ subsetPairs c takeB ∧
    subsetPairs c farA ∧ subsetPairs c farB := by decide +kernel

def ideal (i : Site) : Hue := if i.val < 3 then 0 else if i.val < 5 then 1 else 2

theorem ordered_aim : ∀ c p, aim c (refPair c p).1 (refPair c p).2 =
    side (ideal p.1) (ideal p.2) := by decide +kernel

def Radii (D : Dist V) (f : Site → V) (c : Tag) :=
  Result (chart D f) c

def partLoss (D : Dist V) (f : Site → V) := 9*(96-perimeter D f)

theorem loss_eq (h : Admissible D) (f : Site → V) :
    partLoss D f = 9*eval (chart D f) gap := by
  rw [gap_eq (chart_good h f)]
  simp only [chart_d h,partLoss,perimeter]

theorem loss_pos (h : Admissible D) (f : Site → V) : 0 ≤ partLoss D f := by
  unfold partLoss
  linarith [(half_bound h f).1]

def restricted (D : Dist V) (F : Site → V) (l : List Pair) : ℝ :=
  (l.map fun p => (D (F p.1) (F p.2) - side (ideal p.1) (ideal p.2))^2).sum

theorem subset_bound (h : Admissible D) {f : Site → V} {c : Tag} (hf : Radii D f c)
    (l : List Pair) (hl : subsetPairs c l) :
    restricted D (f ∘ atSite c) l ≤ 576*partLoss D f := by
  let P := l.map (refPair c)
  let v := fun p : Pair => (D (f p.1) (f p.2) - aim c p.1 p.2)^2
  have e : norm2 (chart D f) c = (pairs.map v).sum := by
    rw [norm_eq (chart_good h f)]
    simp only [chart_d h,v]
  have he : restricted D (f ∘ atSite c) l = (P.map v).sum := by
    unfold P restricted
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_def, v, ordered_aim]
    unfold refPair
    rcases le_total (atSite c p.1) (atSite c p.2) with h1 | h1
    · simp [min_eq_left h1,max_eq_right h1]
    · simp only [min_eq_right h1,max_eq_left h1]
      rw [h.symm]
  have ht := (List.Perm.map v (show (P ++ pairs.diff P).Perm pairs from hl)).sum_eq
  rw [List.map_append,List.sum_append] at ht
  have hp : 0 ≤ ((pairs.diff P).map v).sum := by
    apply List.sum_nonneg
    intro w hw
    rcases List.mem_map.mp hw with ⟨i,_,rfl⟩
    exact sq_nonneg _
  rw [he,loss_eq h]
  have hu := hf.2.2
  rw [e] at hu
  linarith

theorem individual (h : Admissible D) {f : Site → V} {c : Tag} (hf : Radii D f c)
    {R : ℝ} (hr : 0 < R) (he : partLoss D f ≤ R^2) (i j : Site) :
    |D (f i) (f j) - aim c i j| ≤ 24*R := by
  have hh := per_coordinate (chart_good h f) c i j
  rw [chart_d h] at hh
  rw [loss_eq h] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith [hf.2.2]

def sumTo (D : Dist V) (f : Site → V) (z : V) := (sites.map fun i => D (f i) z).sum

theorem sumTo_order (D : Dist V) (f : Site → V) (c : Tag) (z : V) :
    sumTo D (f ∘ atSite c) z = sumTo D f z := by
  have he := ((order_perm c).map fun i => D (f i) z).sum_eq
  rw [List.map_map] at he
  exact he

theorem one_extra (h : Admissible D) (f : Site → V) (z : V) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ test (chart D f) sites + 2*t*(72-2*sumTo D f z) + 9*t^2 := by
  let r := weights f sites 1
  have hw := h.cop (r ++ [(z,t)]) (by
    intro p hp
    rcases List.mem_append.mp hp with hh|hh
    · exact weights_nn f _ _ (by norm_num) p hh
    · simp only [List.mem_singleton] at hh
      exact hh ▸ ht)
  rw [chart_test h]
  rw [energy_concat] at hw
  have e1 : energy D r [(z,t)] = t * (72 - 2*sumTo D f z) := by
    simp only [energy,r,weights,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,one_mul,sumTo]
    rw [sum_factor,sum_minus]
    norm_num [show sites.length = 8 by rfl]
  have e2 : energy D [(z,t)] r = t * (72 - 2*sumTo D f z) := by
    simp only [energy,r,weights,List.map_map,Function.comp_def,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,mul_one,sumTo]
    simp_rw [h.symm z]
    rw [sum_factor,sum_minus]
    norm_num [show sites.length = 8 by rfl]
  have e3 : energy D [(z,t)] [(z,t)] = 9*t^2 := by
    simp [energy,h.diag]
    ring
  rw [e1,e2,e3] at hw
  change 0 ≤ energy D r r + _ + _
  linarith

theorem contact_near (h : Admissible D) {f : Site → V} {c : Tag} (hf : Radii D f c)
    {R : ℝ} (hr : 0 < R) (he : partLoss D f ≤ R^2) (z : V) :
    sumTo D (f ∘ atSite c) z ≤ 36 + 3*R := by
  rw [sumTo_order]
  have hh := one_extra h f z (R/2) (by positivity)
  rw [loss_eq h] at he
  apply le_of_mul_le_mul_left _ hr
  nlinarith only [hh,he,hf.2.1,sq_nonneg R]

end Orchard
