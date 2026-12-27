import FaceAxis

/-!
Selection of one position per site for note T. The triangle comparison
allows different tangent triangles for different test parameters.
The wire estimate is written without division.
-/
namespace Orchard.Faces
noncomputable section

/-- Quantities given by a tangent triangle at position v. -/
def Triangle (d s u v r : ℝ) : Prop :=
  ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p ≤ s+u ∧ q ≤ d-s+u ∧
    p ≤ d ∧ q ≤ d ∧ p+q ≤ d+2 ∧
    d*r^2 = (d-v)*p^2 + v*q^2 - d*v*(d-v)

/-- A fixed outer bound on both tangent sides for the chosen position.
The coordinate y keeps both side inequalities compatible. -/
lemma choose_y {d s u c p q : ℝ}
    (h1 : 1 ≤ c) (hs : s ≤ c) (hu : u ≤ s)
    (hp : p ≤ s+u) (hq : q ≤ d-s+u) (ht : p+q ≤ d+2) :
    ∃ y : ℝ, p ≤ y+1 ∧ q ≤ d-y+1 ∧ 1 ≤ y ∧ y ≤ 2*c-1 ∧
      (s = c → |y-c| ≤ max 0 (u-1)) := by
  by_cases h : u ≤ 1
  · refine ⟨max 1 s, ?_, ?_, le_max_left _ _, ?_, ?_⟩
    · linarith [le_max_right (1:ℝ) s]
    · rcases le_total 1 s with e | e
      · rw [max_eq_right e]; linarith
      · rw [max_eq_left e]; linarith
    · exact max_le (by linarith) (by linarith)
    · intro e
      rw [e,max_eq_right h1,sub_self,abs_zero]
      exact le_max_left _ _
  · let y := max (s-(u-1)) (p-1)
    have low : s-(u-1) ≤ y := le_max_left _ _
    have upp : y ≤ s+(u-1) := max_le (by linarith) (by linarith)
    have q1 : y ≤ d+1-q := max_le (by linarith) (by linarith)
    refine ⟨y,by linarith [show p-1 ≤ y from le_max_right _ _],by linarith,
      by linarith,by linarith,?_⟩
    intro e
    rw [abs_le]
    constructor <;> linarith only [low,upp,e,le_max_right (0:ℝ) (u-1)]

/-- Complete the square after both sides of a tangent triangle are
dominated by y+1 and d-y+1. -/
lemma tangent_square {d v c p q y r : ℝ}
    (hd : 0 < d) (hv : 0 ≤ v) (he : v ≤ d)
    (h : d*c = (d+2)*v-d)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ y+1) (hq' : q ≤ d-y+1)
    (eq : d*r^2 = (d-v)*p^2 + v*q^2 - d*v*(d-v)) :
    d^2*r^2 ≤ d^2*(y-c)^2 + 4*(d+1)*v*(d-v) := by
  have w := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hp' 2)
    (mul_nonneg hd.le (sub_nonneg.mpr he))
  have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' 2)
    (mul_nonneg hd.le hv)
  have sub : d^2*(y-c)^2 = (d*y-((d+2)*v-d))^2 := by
    rw [← h]; ring
  rw [sub]
  linarith only [congrArg (fun x : ℝ => d*x) eq,w,z]

lemma gate_square {d v c y r : ℝ} (hd : 0 < d)
    (h : d*c = (d+2)*v-d) (hv : v ≤ d)
    (hy : 1 ≤ y) (hy' : y ≤ 2*c-1)
    (sq : d^2*r^2 ≤ d^2*(y-c)^2 + 4*(d+1)*v*(d-v)) :
    r ≤ phi d v := by
  have near : (y-c)^2 ≤ (1-c)^2 := by nlinarith
  have e : d^2*(1-c)^2 = (d-((d+2)*v-d))^2 := by rw [← h]; ring
  have pp : d^2 * (phi d v)^2 = d^2*v^2 + 4*d*(d-v) := by
    rw [phi_sq hd hv]; field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left near (sq_nonneg d)
  have h2 : d^2*r^2 ≤ d^2*phi d v ^ 2 := by linarith only [sq,h1,e,pp]
  have h3 := le_of_mul_le_mul_left h2 (by positivity : 0 < d^2)
  nlinarith only [h3,phi_pos d v]

lemma inner_square {d v c y u r : ℝ}
    (hd : 0 < d) (hv : 15/4 ≤ v) (h : d*c = (d+2)*v-d)
    (hy : |y-c| ≤ max 0 (u-1)) (hu : d*u^2 ≤ d*u+c*(d-c))
    (sq : d^2*r^2 ≤ d^2*(y-c)^2 + 4*(d+1)*v*(d-v)) :
    r^2 ≤ 5*v-2 := by
  have hnear := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hnear
  apply le_of_mul_le_mul_left _ (by positivity : 0 < d^2)
  have v1 : 4*v ≤ 4*v^2 := by nlinarith
  by_cases ht : u ≤ 2
  · have h2 : (y-c)^2 ≤ 1 := by
      have ht' : max 0 (u-1) ≤ 1 := max_le (by norm_num) (by linarith)
      nlinarith only [hnear,ht',le_max_left (0:ℝ) (u-1)]
    linarith only [sq,mul_le_mul_of_nonneg_left h2 (sq_nonneg d),
      mul_le_mul_of_nonneg_left v1 hd.le,mul_le_mul_of_nonneg_left hv (sq_nonneg d),sq_nonneg d,sq_nonneg v]
  · rw [max_eq_right (by linarith : 0 ≤ u-1)] at hnear
    have h2 : d*(y-c)^2 ≤ d*c-d := by
      linarith only [hu,mul_le_mul_of_nonneg_left hnear hd.le,sq_nonneg c,
        mul_le_mul_of_nonneg_left (le_of_not_ge ht) hd.le]
    have hz : 6*v ≤ 4*v^2 := by nlinarith
    rw [h] at h2
    linarith only [sq,mul_le_mul_of_nonneg_left h2 hd.le,mul_le_mul_of_nonneg_left hz hd.le,sq_nonneg v]
def pick (d s : ℝ) : ℝ := max (15/4) ((s+1)*d/(d+2))

lemma pick_window {d s : ℝ} (hd : 8 ≤ d) (hs : s ≤ d/2) :
    15/4 ≤ pick d s ∧ pick d s ≤ d/2 := by
  refine ⟨le_max_left _ _, max_le (by linarith) ?_⟩
  rw [div_le_iff₀ (by linarith : 0 < d+2)]
  nlinarith

lemma aux_c {d s v : ℝ} (hd : 8 ≤ d) (hv : v = pick d s) :
    ∃ c : ℝ, d*c = (d+2)*v - d ∧ 1 ≤ c ∧ s ≤ c ∧ (v ≠ 15/4 → s = c) := by
  have pd : 0 < d := by linarith
  have pd2 : 0 < d + 2 := by linarith
  let c := ((d+2)*v-d) / d
  have hc : d*c = (d+2)*v-d := mul_div_cancel₀ _ pd.ne'
  have vl : 15/4 ≤ v := hv ▸ le_max_left _ _
  have vm : (s+1)*d/(d+2) ≤ v := hv ▸ le_max_right _ _
  rw [div_le_iff₀ pd2] at vm
  refine ⟨c,hc,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ pd
    nlinarith only [hc,vl,mul_le_mul_of_nonneg_left vl pd.le,pd]
  · apply le_of_mul_le_mul_left _ pd
    linarith only [hc,vm]
  · intro ne
    have vv : v = (s+1)*d/(d+2) := by
      unfold pick at hv
      exact hv.trans ((max_choice (15/4) ((s+1)*d/(d+2))).resolve_left
        (by rw [← hv]; exact ne))
    rw [eq_div_iff pd2.ne'] at vv
    apply mul_left_cancel₀ pd.ne'
    linarith only [hc,vv]

/-- The three bounds at the chosen position in the nearer orientation. -/
theorem one_position {d s u v r : ℝ}
    (hd : 8 ≤ d) (hs : s ≤ d/2) (hu : u ≤ s)
    (hw : d*u^2 ≤ d*u+s*(d-s)) (hv : v = pick d s)
    (tri : Triangle d s u v r) :
    r ≤ phi d v ∧ r ≤ 8/17*v + 169/68 ∧ (v ≤ 17/4 → r ≤ 40/9) := by
  obtain ⟨c,hc,h1,h2,h3⟩ := aux_c hd hv
  have pd : 0 < d := by linarith
  obtain ⟨vl,vr⟩ := pick_window hd hs
  rw [← hv] at vl vr
  obtain ⟨p,q,hp,hq,ps,qs,_,_,ht,eq⟩ := tri
  obtain ⟨y,py,qy,yy,yy',near⟩ := choose_y h1 h2 hu ps qs ht
  have dv : v ≤ d := by linarith
  have sq := tangent_square pd (by linarith) dv hc hp hq py qy eq
  have gate := gate_square pd hc dv yy yy' sq
  refine ⟨gate,?_⟩
  by_cases h : v = 15/4
  · rw [h] at gate dv ⊢
    have z := phi_sq pd dv
    have a : 0 ≤ (15/4:ℝ) / d := by positivity
    have b : phi d (15/4) ≤ 17/4 := by nlinarith only [z,a]
    constructor
    · linarith
    · intro _
      linarith
  · have sc := h3 h
    rw [sc] at hw
    have st := inner_square pd vl hc (near sc) hw sq
    constructor
    · nlinarith only [st,sq_nonneg (r - 85/16)]
    · intro q0
      nlinarith only [st,q0]
end
end Orchard.Faces
