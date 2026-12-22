import Discrete
namespace Orchard.Agreement
variable {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

def kappa (D E S : 𝕜) : 𝕜 :=
  ((D+E)*D-S) / ((D+E)^2-S)

theorem positive_denominator {D E S : 𝕜} (hd : 0 ≤ D) (he : 0 < E)
    (h : 2*S ≤ (D+E)^2+D^2) : 0 < (D+E)^2-S := by
  nlinarith only [h,sq_pos_of_pos he,mul_nonneg hd he.le]

theorem kappa_antitone {D E s t : 𝕜} (hd : 0 ≤ D) (he : 0 < E)
    (ht : 2*t ≤ (D+E)^2+D^2) (hs : 2*s ≤ (D+E)^2+D^2) :
    kappa D E t ≤ kappa D E s ↔ s ≤ t := by
  unfold kappa
  have tp := positive_denominator hd he ht
  have sp := positive_denominator hd he hs
  rw [div_le_div_iff₀ tp sp]
  have hp := mul_pos he (add_pos_of_nonneg_of_pos hd he)
  constructor
  · intro h
    by_contra! g
    linarith only [h,mul_pos (sub_pos.mpr g) hp]
  · intro h
    linarith only [mul_nonneg (sub_nonneg.mpr h) hp.le]

/-- The sharp lower kappa bound for non-perfect agreement. -/
theorem kappa_floor {d : ι → 𝕜} {q : ι → ι → 𝕜}
    (hd : ∀ i, 0 ≤ d i) (h : ∀ i j, 0 ≤ q i j)
    (hz : ∀ i, q i i = 0) (e : 0 < err q) :
    -err q/(2*mass d + err q) ≤ kappa (mass d) (err q) (dot d q) := by
  have d0 := mass_nonneg hd
  have z := dot_upper hd h hz
  have p := positive_denominator d0 e z
  unfold kappa
  rw [div_le_div_iff₀ (by linarith : 0 < 2*mass d + err q) p]
  linarith only [mul_le_mul_of_nonneg_left z (add_nonneg d0 e.le)]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem odd_top (D j : 𝕜) :
    2*((D+j)*(D+(j+1))+(j+1)*j)+1 =
      (D+(j+(j+1)))^2+D^2 := by ring
omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem even_top (D j : 𝕜) :
    2*((D+j)*(D+j)+j*j)=(D+(j+j))^2+D^2 := by ring
end Orchard.Agreement
