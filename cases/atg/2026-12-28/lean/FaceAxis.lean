import FaceSum

/-!
The common error function on a diameter in note T.  The proof uses
the chord inequality for a square root of a quadratic, checked by
a polynomial identity, and the elementary tangent bound.
-/
namespace Orchard.Faces
open Real
noncomputable section

def phi (d h : ℝ) := √(h^2 + 4*(1-h/d))
def err (d h : ℝ) := phi d h - h

lemma phi_pos (d h : ℝ) : 0 ≤ phi d h := Real.sqrt_nonneg _

lemma phi_sq {d x : ℝ} (hd : 0 < d) (hx : x ≤ d) :
    phi d x ^ 2 = x^2 + 4*(1-x/d) := by
  apply Real.sq_sqrt
  have h := (div_le_one hd).mpr hx
  nlinarith [sq_nonneg x]

lemma err_pos {d x : ℝ} (hd : 0 < d) (hx : x ≤ d) : 0 ≤ err d x := by
  have c := (div_le_one hd).mpr hx
  unfold err
  nlinarith [phi_sq hd hx,phi_pos d x]

lemma err_tangent {d x : ℝ} (hd : 0 < d) (hx' : x ≤ d) :
    x * err d x ≤ 2 - 2*x/d := by
  unfold err
  rw [mul_div_assoc]
  nlinarith [phi_sq hd hx',sq_nonneg (phi d x - x)]

/-- A quadratic with leading coefficient one, compared on a segment
with a nonnegative affine upper bound of slope in [-1,1]. -/
lemma quadratic_chord {l r L R v t A : ℝ} (hl : l^2+4-A*l ≤ L^2)
    (hr : r^2+4-A*r ≤ R^2) (hs : (R-L)^2 ≤ (r-l)^2)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hv : v = (1-t)*l + t*r) :
    √(v^2+4-A*v) ≤ (1-t)*L + t*R := by
  rw [Real.sqrt_le_iff]
  have e := sub_nonneg.mpr ht'
  refine ⟨by positivity,?_⟩
  rw [hv]
  have h := mul_le_mul_of_nonneg_left hs (mul_nonneg ht e)
  linarith only [h,mul_le_mul_of_nonneg_left hl e,mul_le_mul_of_nonneg_left hr ht]

lemma err_line {d x t : ℝ} (hd : 8 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hx : x = (1-t)*(15/4) + t*(d-15/4)) :
    err d x ≤ (1-t)*(1/2-30/(17*d)) + t*(30/(17*d)) := by
  have pd : 0 < d := by linarith
  have c : 0 ≤ 30/(17*d) := by positivity
  have c' : 30/(17*d) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity : 0 < 17*d)]
    linarith
  have c1 : (15/4:ℝ)^2+4-4/d*(15/4) ≤ (17/4-30/(17*d))^2 := by
    have z : 4/d*(15/4) = 2*(17/4)*(30/(17*d)) := by field_simp; ring
    nlinarith only [z,sq_nonneg (30/(17*d))]
  have c2 : (d-15/4)^2+4-4/d*(d-15/4) ≤ (d-15/4+30/(17*d))^2 := by
    have z : 4-4/d*(d-15/4) = 2*(17/4)*(30/(17*d)) := by field_simp; ring
    nlinarith only [z,sq_nonneg (30/(17*d)),mul_le_mul_of_nonneg_right hd c]
  have c3 : (d-15/4+30/(17*d)-(17/4-30/(17*d)))^2 ≤ (d-15/4-15/4)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have ans := quadratic_chord c1 c2 c3 (by linarith) (by linarith) ht ht' hx
  unfold err phi
  rw [show x^2 + 4*(1-x/d) = x^2 + 4 - 4/d*x by ring]
  linarith only [ans,hx]

lemma err_total {d x : ℝ} (hd : 8 ≤ d) (hx : Window d x) :
    err d x + err d (d-x) ≤ 1/2 := by
  have hp : 0 < d-15/2 := by linarith
  let t := (x-15/4)/(d-15/2)
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hp.le
  have h1 : t ≤ 1 := (div_le_one hp).mpr (by linarith [hx.2])
  have h : x = (1-t)*(15/4)+t*(d-15/4) := by
    have u : t * (d-15/2) = x-15/4 := div_mul_cancel₀ _ hp.ne'
    linarith
  have u := err_line hd h0 h1 h
  have v := err_line (x := d-x) hd (sub_nonneg.mpr h1) (by linarith) (by linarith)
  linarith only [u,v]

lemma err_narrow {d x : ℝ} (h : 17/4 ≤ x) (h' : 17/4 ≤ d-x) :
    err d x + err d (d-x) ≤ 8/17 := by
  have hp : 0 < d := by linarith
  have k : ∀ y : ℝ, 17/4 ≤ y → y ≤ d → err d y ≤ 8/17 * (1-y/d) := by
    intro y hy he
    have a := err_pos hp he
    have b := err_tangent hp he
    rw [mul_div_assoc] at b
    nlinarith only [b,mul_le_mul_of_nonneg_right hy a]
  have v := k x h (by linarith)
  have w := k (d-x) h' (by linarith)
  rw [sub_div,div_self hp.ne'] at w
  linarith only [v,w]

theorem diameter_errors {d : ℝ} (hd : 8 ≤ d) : Errors d (err d) where
  bound := by
    intro x hx
    have hp : 0 < d := by linarith
    exact ⟨err_pos hp (by linarith [hx.2]),
      by linarith only [err_total hd hx,err_pos hp (show d-x ≤ d by linarith [hx.1])]⟩
  total := fun _ hx => err_total hd hx
  small := by
    intro x _ hx
    exact err_narrow (le_min_iff.mp hx).1 (le_min_iff.mp hx).2

end
end Orchard.Faces
