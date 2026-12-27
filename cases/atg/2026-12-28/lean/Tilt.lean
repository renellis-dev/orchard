import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Angle certificate for note N. The limiting counts, their weighted bound
(4), and the geometric midpoint estimates (9) are explicit hypotheses.
The arithmetic part of the argument, including the two endpoint cases
and convex interpolation, is proved without numerical tolerances.
-/
namespace Orchard.Tilt

noncomputable section
open Real

def halfA (a : ℝ) : ℝ := √((1+a)/2)
def halfB (a : ℝ) : ℝ := √((1-a)/2)
def root (u g : ℝ) : ℝ := √(u*(u+g))

def price (a u v g : ℝ) : ℝ :=
  3/2+u+v - halfA a * (root u g + (1-g)/2) -
    halfB a * (root v (1-g) + g/2)

def Test (r S p c b : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    r * (c^2 + t*b^2) ≤
      2*t*b*(S-p) + √(c^2 + t^2*b^2)*(2*p-r)

/-- (9) is homogeneous in both displacement lengths. -/
lemma rescale {r S p c b : ℝ} (h : Test r S p c b)
    (s t R : ℝ) (hs : 0 < s) (ht : 0 < t) (hR : 0 ≤ R)
    (he : (s*c)^2+(t*b)^2 = R^2) :
    r*(s*c^2 + t*b^2) ≤ 2*t*b*(S-p) + R*(2*p-r) := by
  have h1 : √(c^2+(t/s)^2*b^2) = R/s := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    field_simp
    linear_combination he
  have H := h (t/s) (div_pos ht hs)
  rw [h1] at H
  field_simp at H
  rw [mul_comm s]
  exact (div_le_div_iff_of_pos_right hs).mp H

lemma half_coordinates {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    0 < halfA a ∧ 0 ≤ halfB a ∧ (halfA a)^2 + (halfB a)^2 = 1 ∧
    (halfB a = 0 → a = 1) := by
  have h₁ : 0 < (1+a)/2 := by linarith
  have h₂ : 0 ≤ (1-a)/2 := by linarith
  have e := Real.sq_sqrt h₂
  unfold halfA halfB
  refine ⟨Real.sqrt_pos.2 h₁,Real.sqrt_nonneg _,?_,?_⟩
  · rw [Real.sq_sqrt h₁.le,e]
    ring
  · intro h
    rw [h] at e
    linarith

lemma root_square {u g : ℝ} (hu : 0 ≤ u) (hg : 0 ≤ g) :
    (root u g)^2 + (g/2)^2 = (u+g/2)^2 := by
  unfold root
  rw [Real.sq_sqrt (by positivity)]
  ring
/-- A nonnegative loss. This avoids normalizing at a vanishing axis. -/
lemma loss_nonneg {c b u g : ℝ} (hn : c^2+b^2 = 1)
    (hu : 0 ≤ u) (hg : 0 ≤ g) :
    0 ≤ u+g/2-c*root u g-b*g/2 := by
  have h := root_square hu hg
  have hs : (c*root u g + b*g/2)^2 + (b*root u g-c*g/2)^2 = (u+g/2)^2 := by
    linear_combination ((root u g)^2+(g/2)^2)*hn + h
  nlinarith [sq_nonneg (b*root u g-c*g/2)]

/-- Combine one orientation of the midpoint bounds. If its first
axis collapses, this estimate needs the corresponding tilt to vanish.
If the second axis collapses the first projection already has rate ≥ r. -/
lemma one_orientation {r S p c b u g : ℝ}
    (hr : 0 ≤ r) (hS : r ≤ S) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hn : c^2+b^2 = 1) (hu : 0 ≤ u) (hg : 0 < g)
    (hz : c = 0 → u = 0) (h : Test r S p c b) :
    0 ≤ g*(S-r)-2*u*(r-p)+r*(u+g/2-c*root u g-b*g/2) := by
  have hd := mul_nonneg hr (loss_nonneg hn hu hg.le)
  have hk := mul_nonneg hg.le (sub_nonneg.mpr hS)
  rcases hu.eq_or_lt with e|hu'
  · rw [← e] at ⊢ hd
    linarith only [hd,hk]
  have hc' : 0 < c := lt_of_le_of_ne hc (fun e => hu'.ne (hz e.symm).symm)
  rcases hb.eq_or_lt with e|hb'
  · subst b
    have h' := h 1 one_pos
    have h1 : c^2 = 1 := by linarith
    simp [h1] at h'
    have h2 : 0 ≤ u*(p-r) := mul_nonneg hu (by linarith)
    linarith only [hk,hd,h2]
  have ha : 0 < root u g := by unfold root; positivity
  let s := root u g/c
  let t := g/2/b
  have hs : s*c=root u g := div_mul_cancel₀ _ hc'.ne'
  have ht : t*b=g/2 := div_mul_cancel₀ _ hb'.ne'
  have he : (s*c)^2+(t*b)^2=(u+g/2)^2 := by
    rw [hs,ht]
    exact root_square hu hg.le
  have h0 := rescale h s t (u+g/2) (div_pos ha hc')
    (div_pos (by positivity) hb') (by positivity) he
  linear_combination h0 - r*c*hs - (r*b-2*(S-p))*ht
/-- Both orientations and the collision inequality (4) force the
reverse of (8). L represents the per-bit logarithm of Z. -/
theorem obstruction {a u v g r S p q L : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hg : 0 < g) (hg' : g < 1)
    (hz : a = 1 → v = 0)
    (hr : 0 ≤ r) (hS : r ≤ S)
    (h₁ : Test r S p (halfA a) (halfB a))
    (h₂ : Test r S q (halfB a) (halfA a))
    (hZ : S-r-2*u*(r-p)-2*v*(r-q) ≤ r+L) :
    -L ≤ r * price a u v g := by
  obtain ⟨hc,hb,hn,he⟩ := half_coordinates ha ha'
  have H := one_orientation hr hS hc.le hb hn hu hg
    (fun e => False.elim (hc.ne' e)) h₁
  have H' := one_orientation hr hS hb hc.le
    ((add_comm _ _).trans hn) hv (sub_pos.mpr hg') (fun e => hz (he e)) h₂
  unfold price
  linear_combination H + H' + hZ

lemma sqrt_interpolate {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    (1-t)*√x+t*√y ≤ √((1-t)*x+t*y) := by
  have hd : 0 ≤ t*(1-t)*(√x-√y)^2 :=
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hu)) (sq_nonneg _)
  have hb : ((1-t)*√x+t*√y)^2 ≤ (1-t)*x+t*y := by
    linear_combination hd + (1-t)*(Real.sq_sqrt hx) + t*(Real.sq_sqrt hy)
  exact (le_sqrt_of_sq_le hb)

/-- Convexity with respect to the cosine, including both endpoints. -/
lemma price_interpolate {l h t u v g : ℝ}
    (hl : 0 ≤ l) (ho : l ≤ h) (hh : h ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hg : 0 < g) (hg' : g < 1) :
    price ((1-t)*l+t*h) u v g ≤
    (1-t)*price l u v g+t*price h u v g := by
  have h₁ : (1-t)*halfA l+t*halfA h ≤ halfA ((1-t)*l+t*h) := by
    unfold halfA
    rw [show (1+((1-t)*l+t*h))/2=(1-t)*((1+l)/2)+t*((1+h)/2) by ring]
    exact sqrt_interpolate (by linarith) (by linarith) ht ht'
  have h₂ : (1-t)*halfB l+t*halfB h ≤ halfB ((1-t)*l+t*h) := by
    unfold halfB
    rw [show (1-((1-t)*l+t*h))/2=(1-t)*((1-l)/2)+t*((1-h)/2) by ring]
    exact sqrt_interpolate (by linarith) (by linarith) ht ht'
  have hc : 0 ≤ root u g + (1-g)/2 :=
    add_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hb : 0 ≤ root v (1-g) + g/2 :=
    add_nonneg (Real.sqrt_nonneg _) (by linarith)
  unfold price
  linear_combination mul_le_mul_of_nonneg_right h₁ hc + mul_le_mul_of_nonneg_right h₂ hb
lemma interpolation_strict {l a h u v g r L : ℝ}
    (hl : 0 ≤ l) (hla : l ≤ a) (hah : a ≤ h) (hh : h ≤ 1)
    (hg : 0 < g) (hg' : g < 1) (hr : 0 ≤ r)
    (left : r*price l u v g < -L) (right : r*price h u v g < -L) :
    r*price a u v g < -L := by
  rcases (hla.trans hah).eq_or_lt with e|e
  · rwa [show a = l by linarith]
  let t := (a-l)/(h-l)
  have hd := sub_pos.mpr e
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hla) hd.le
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  have he : (1-t)*l+t*h=a := by
    linear_combination div_mul_cancel₀ (a-l) hd.ne'
  have h := price_interpolate (u:=u) (v:=v) hl e.le hh ht ht' hg hg'
  rw [he] at h
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h hr)
  rcases ht.eq_or_lt with ht0|htp
  · simpa [← ht0] using left
  have h₁ := mul_lt_mul_of_pos_left right htp
  have h₂ := mul_le_mul_of_nonneg_left left.le (sub_nonneg.mpr ht')
  linear_combination h₁ + h₂

/-- The alpha and beta variables are sums of the two log weights.
All empirical estimates are at the subsequential limit. -/
lemma weight_cancel {u v r S p q L α β : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : p ≤ r-α/2) (hq : q ≤ r-β/2)
    (hs : S ≤ 2*r+L+u*α+v*β) :
    S-r-2*u*(r-p)-2*v*(r-q) ≤ r+L := by
  linear_combination hs + 2*mul_le_mul_of_nonneg_left hp hu +
    2*mul_le_mul_of_nonneg_left hq hv

/-- The two verified endpoints rule out every limiting high-value
collision group on the entire closed interval. No geometric hypotheses
are hidden in a numeric test. -/
theorem interval_obstruction {l a h u v g r S p q L α β : ℝ}
    (hl : 0 ≤ l) (hla : l ≤ a) (hah : a ≤ h) (hh : h ≤ 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hg : 0 < g) (hg' : g < 1)
    (hz : h = 1 → v = 0) (hr : 0 ≤ r) (hS : r ≤ S)
    (h₁ : Test r S p (halfA a) (halfB a))
    (h₂ : Test r S q (halfB a) (halfA a))
    (hp : p ≤ r-α/2) (hq : q ≤ r-β/2)
    (hs : S ≤ 2*r+L+u*α+v*β)
    (left : r*price l u v g < -L) (right : r*price h u v g < -L) : False := by
  have he := interpolation_strict hl hla hah hh hg hg' hr left right
  have hZ := weight_cancel hu hv hp hq hs
  exact (not_le.mpr he) (obstruction (hl.trans hla) (hah.trans hh)
    hu hv hg hg' (fun e => hz (by linarith)) hr hS h₁ h₂ hZ)
end
end Orchard.Tilt
