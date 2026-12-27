import FaceOrder

/-!
The short-diameter regimes and the final implication in normalized
units. The quadratic wire input on three sites is used with polynomial
weights, so the height bound needs no optimization over a square root.
-/
namespace Orchard.Faces
open Finset
noncomputable section

def Wire3 (d s u : ℝ) : Prop :=
  ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    4*(a*b*d + a*c*(s+u) + b*c*(d-s+u)) ≤ (d+1)*(a+b+c)^2

lemma height_from_wires {d s u : ℝ} (hd : 0 < d)
    (hs : 0 ≤ s) (he : s ≤ d) (hu : 0 ≤ u) (hw : Wire3 d s u) :
    d*u^2 ≤ d*u+s*(d-s) := by
  by_cases h : u ≤ 1
  · have hz : u^2 ≤ u := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hz hd.le,
      mul_nonneg hs (sub_nonneg.mpr he)]
  · have a : 0 ≤ d*(u-1)+s := by nlinarith
    have b : 0 ≤ d*u-s := by nlinarith
    have w := hw (d*(u-1)+s) (d*u-s) d a b hd.le
    apply le_of_mul_le_mul_left _ hd
    linarith only [w]

lemma midpoint_sides {d p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (pmax : p ≤ d) (qmax : q ≤ d) (h : p+q ≤ d+2) :
    p^2 + q^2 ≤ d^2 + 4 := by
  rcases le_total (p+q) d with e | e
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr pmax) (sub_nonneg.mpr qmax)]

lemma midpoint_site {d s u r : ℝ} (hd : 7 ≤ d) (he : d ≤ 8)
    (tri : Triangle d s u (d/2) r) : r ≤ (1+15/16*d)/2 := by
  obtain ⟨p,q,hp,hq,_,_,pm,qm,h,z⟩ := tri
  have pp := midpoint_sides hp hq pm qm h
  have pd : 0 < d := by linarith
  have t : 4*r^2 ≤ d^2+8 := by
    apply le_of_mul_le_mul_left _ pd
    linarith only [z,mul_le_mul_of_nonneg_left pp pd.le]
  have c : d^2+8 ≤ (1+15/16*d)^2 := by
    nlinarith only [hd,he,mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr he)]
  nlinarith only [t,c,hd]

variable {ι : Type*} [Fintype ι]

lemma common_center {m : ℕ} {F f : ι → ℝ} (count : Fintype.card ι = 2*m)
    (cost : ∀ i, F i ≤ (∑ j, f j) - f i) :
    (∑ i, F i) ≤ (2*(m:ℝ)-1)*(∑ j, f j) := by
  have t := Finset.sum_le_sum (s := univ) (fun i _ => cost i)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card_univ,count] at t
  push_cast at t
  linarith only [t]

theorem short_diameter {m : ℕ} {d : ℝ} {F z : ι → ℝ} (hm : 9 ≤ m)
    (count : Fintype.card ι = 2*m) (hd : 0 ≤ d) (he : d ≤ 7)
    (cost : ∀ i, F i ≤ (∑ j, z j) - z i)
    (var : (∑ j, z j)^2 ≤ (m:ℝ)^2*d*(d+1)) :
    ∑ i, F i ≤ 2*m*((m:ℝ)-1)*(d+1) := by
  have mr : (9:ℝ) ≤ m := by exact_mod_cast hm
  have w : d*(d+1) ≤ (16/17*(d+1))^2 := by nlinarith
  have z1 : (∑ j, z j) ≤ m*(16/17*(d+1)) := by
    have z2 : (∑ j, z j)^2 ≤ ((m:ℝ)*(16/17*(d+1)))^2 := by
      linarith only [var,mul_le_mul_of_nonneg_left w (sq_nonneg (m:ℝ))]
    nlinarith only [z2,show 0 ≤ (m:ℝ)*(16/17*(d+1)) by positivity]
  have z3 := mul_le_mul_of_nonneg_left z1 (by linarith : 0 ≤ 2*(m:ℝ)-1)
  linarith only [common_center count cost,z3,
    mul_le_mul_of_nonneg_right mr (by positivity : 0 ≤ (m:ℝ)*(d+1))]

lemma middle_diameter {m : ℕ} {d : ℝ} {F s u f : ι → ℝ} {p q : ι}
    (hm : 9 ≤ m) (count : Fintype.card ι = 2*m) (hd : 7 ≤ d) (he : d ≤ 8)
    (eq : q ≠ p) (hp : f p = d/2) (hq : f q = d/2)
    (tri : ∀ i, Triangle d (s i) (u i) (d/2) (f i))
    (cost : ∀ i, F i ≤ (∑ j, f j) - f i) :
    ∑ i, F i ≤ 2*m*((m:ℝ)-1)*(d+1) := by
  have mr : (9:ℝ) ≤ m := by exact_mod_cast hm
  have c := leave_two univ f (mem_univ p) (mem_univ q) eq
    (fun j _ => midpoint_site hd he (tri j))
  rw [card_univ,count,hp,hq] at c
  push_cast at c
  have z := mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 2*(m:ℝ)-1)
  have pd : 0 < d := by linarith
  have t := mul_le_mul_of_nonneg_right mr (by positivity : 0 ≤ (m:ℝ)*d)
  have w := mul_nonneg (by linarith : 0 ≤ (m:ℝ)-1) (by linarith : 0 ≤ 1-d/16)
  linarith only [common_center count cost,z,t,w]
/-- Scaled data from the diameter segment. The three-point spectral
estimate and CAT comparisons are independent hypotheses. Variance
needs only a center with the indicated sum of distances. -/
structure Diameter (m : ℕ) (d : ℝ) (f : ι → ℝ → ℝ) (F s u : ι → ℝ)
    (p q : ι) : Prop where
  count : Fintype.card ι = 2*m
  nonneg : 0 ≤ d
  lo : s p = 0
  hi : s q = d
  height : ∀ i, 0 ≤ u i ∧ u i ≤ s i ∧ u i ≤ d-s i
  source : ∀ i, Wire3 d (s i) (u i)
  halfplane : ∀ i v, 0 ≤ v → v ≤ d → Triangle d (s i) (u i) v (f i v)
  atP : ∀ v, 0 ≤ v → v ≤ d → f p v = v
  atQ : ∀ v, 0 ≤ v → v ≤ d → f q v = d-v
  nn : ∀ i v, 0 ≤ v → v ≤ d → 0 ≤ f i v
  lip : ∀ i v h, 0 ≤ v → v ≤ d → 0 ≤ h → h ≤ d → f i h ≤ f i v + |h-v|
  catD : ∀ i v h, 0 ≤ v → v ≤ h → h ≤ d →
    (d-v)*((f i h)^2-h^2) ≤ (d-h)*((f i v)^2-v^2)
  catO : ∀ i v h, 0 ≤ h → h ≤ v → v ≤ d →
    v*((f i h)^2-(d-h)^2) ≤ h*((f i v)^2-(d-v)^2)
  face : ∀ i h, 0 ≤ h → h ≤ d → F i ≤ (∑ j, f j h) - f i h
  bary : ∃ z : ι → ℝ, (∀ i, F i ≤ (∑ j, z j) - z i) ∧
    (∑ j, z j)^2 ≤ (m:ℝ)^2*d*(d+1)

lemma in_segment {d h : ℝ} (hh : Window d h) : 0 ≤ h ∧ h ≤ d :=
  ⟨by linarith [hh.1],by linarith [hh.2]⟩

lemma projected_profiles {m : ℕ} {d : ℝ} {f : ι → ℝ → ℝ} {F s u : ι → ℝ} {p q : ι}
    (D : Diameter m d f F s u p q) (hd : 0 < d) (i : ι) :
    Profile d (s i) (u i) (f i) where
  ht := (D.height i).2.1
  ht' := (D.height i).2.2
  mass := by
    obtain ⟨a,b,c⟩ := D.height i
    exact height_from_wires hd (by linarith) (by linarith) a (D.source i)
  tri := fun v a => D.halfplane i v (in_segment a).1 (in_segment a).2
  towardD := fun v h a b e => D.catD i v h (in_segment a).1 e (in_segment b).2
  towardO := fun v h a b e => D.catO i v h (in_segment b).1 e (in_segment a).2
  lip := fun v h a b => D.lip i v h (in_segment a).1 (in_segment a).2
    (in_segment b).1 (in_segment b).2

/-- Full normalized geometric implication when the shared price
exceeds the diameter, in units of the difference. -/
theorem overlapping {m : ℕ} {d : ℝ} {f : ι → ℝ → ℝ} {F s u : ι → ℝ} {p q : ι}
    (hm : 9 ≤ m) (D : Diameter m d f F s u p q) :
    ∑ i, F i ≤ 2*m*((m:ℝ)-1)*(d+1) := by
  rcases le_total d 7 with h | h
  · obtain ⟨z,hz,v⟩ := D.bary
    exact short_diameter hm D.count D.nonneg h hz v
  have pd : 0 < d := by linarith
  rcases le_total d 8 with g | g
  · have ne : q ≠ p := by
      intro e
      have a := D.hi
      rw [e,D.lo] at a
      linarith
    have hp : 0 ≤ d/2 := by linarith
    have ht : d/2 ≤ d := by linarith
    exact middle_diameter hm D.count h g ne (D.atP _ hp ht)
      (show f q (d/2) = d/2 by rw [D.atQ _ hp ht];ring)
      (fun i => D.halfplane i _ hp ht) (fun i => D.face i _ hp ht)
  · classical
    exact large_diameter hm D.count g (projected_profiles D pd)
      (fun i v w => D.nn i v (in_segment w).1 (in_segment w).2)
      D.lo D.hi (fun v w => D.atP v (in_segment w).1 (in_segment w).2)
      (fun v w => D.atQ v (in_segment w).1 (in_segment w).2)
      (fun i v w => D.face i v (in_segment w).1 (in_segment w).2)

end
end Orchard.Faces
