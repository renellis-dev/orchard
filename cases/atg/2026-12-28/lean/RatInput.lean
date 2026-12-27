import Rate

/- A rational supply is entered directly. Its denominator is never required
to be dyadic. It contributes to the common divisor of the image, but does
not affect the required precision on the error terms. -/
open Filter Finset
noncomputable section
namespace Orchard.Cover

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (F : Λ → Type) [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {C R : Type} [Fintype C] {D : Λ → Type}
    (Y : C → ℚ) (r : C → R) (w : C → Words D)

def qpow (n : ℕ) (z : Fin n → C) : ℚ := ∏ p, Y (z p)
def qimage (n : ℕ) {J : Type} [Fintype J]
    (U : J → Words (Grouped F n) → (Fin n → R) → ℤ)
    (V : J → ∀ i, Grouped F n i → Grouped D n i → ℤ)
    (x y : Words (Grouped F n)) : ℚ :=
  ∑ j, ∑ z, (U j x (centerPow r n z) : ℚ) * qpow Y n z *
     ∏ i, (V j i (y i) (leavesPow w n z i):ℚ)

/-- Power n at precision c. Every local matrix is given by an integer
numerator divided by 2^(h*n). Both errors act simultaneously. -/
def QModularBlock (n c h : ℕ) (b : ℝ) : Prop :=
  ∃ j : ℕ, 0 < j ∧ (j : ℝ) ≤ b ∧
  ∃ (U : Fin j → Words (Grouped F n) → (Fin n → R) → ℤ)
    (V : Fin j → ∀ i, Grouped F n i → Grouped D n i → ℤ)
    (Z : Words (Grouped F n) → Words (Grouped F n) → ℤ)
    (L : Words (Grouped F n) → Words (Grouped F n) → ℚ),
    (∀ l x z, |U l x z| ≤ (2:ℤ)^(2*h*n)) ∧
    (∀ l i x z, |V l i x z| ≤ (2:ℤ)^(2*h*n)) ∧
    (∀ x y, (if x=y then (1:ℚ) else 0) =
       qimage F Y r w n U V x y /
         (2:ℚ)^((Fintype.card Λ+1)*h*n) + (2:ℚ)^(c*n)*(Z x y:ℚ) + L x y) ∧
    (∀ x y, |L x y| ≤ 1/(2:ℚ)^(c*n))

/-- Exact equality in every coordinate of the star at the identical power. -/
def QExactBlock (n : ℕ) (b : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J), 0 < Fintype.card J ∧ (Fintype.card J:ℝ) ≤ b ∧
  ∃ (A : J → Words (Grouped F n) → (Fin n → R) → ℚ)
    (T : J → ∀ i, Grouped F n i → Grouped D n i → ℚ),
    ∀ x y : Words (Grouped F n), (if x=y then (1:ℚ) else 0) =
      ∑ j : J, ∑ z : Fin n → C,
        A j x (centerPow r n z) * qpow Y n z *
           ∏ i, T j i (y i) (leavesPow w n z i)

def QModularRate (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ h : ℕ, ∀ᶠ n : ℕ in atTop,
    QModularBlock F Y r w n c h ((2:ℝ)^((γ+ε)*n))

def QExactRate (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    QExactBlock F Y r w n ((2:ℝ)^((γ+ε)*n))

lemma integerize {I : Type} [Fintype I] (f : I → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : I → ℤ, ∀ i, (g i:ℚ) = d * f i := by
  let d := ∏ i, (f i).den
  have hd : 0 < d := prod_pos fun i _ => (f i).den_pos
  have hh (i : I) : ∃ z : ℤ, (z:ℚ) = d * f i := by
    obtain ⟨t,ht⟩ := dvd_prod_of_mem (fun i => (f i).den) (mem_univ i)
    change d = (f i).den * t at ht
    refine ⟨(f i).num * t, ?_⟩
    rw [ht, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.mul_den_eq_num]
    ring
  choose g hg using hh
  exact ⟨d,hd,g,hg⟩

variable {Y : C → ℚ} {A : C → ℤ} {d : ℕ}

omit [Fintype C] in
lemma clear_qpow (h : ∀ z, (A z:ℚ) = d * Y z) (n : ℕ) (z : Fin n → C) :
    (coeffPow A n z : ℚ) = (d:ℚ)^n * qpow Y n z := by
  simp [coeffPow, qpow, h, prod_mul_distrib]

omit [DecidableEq Λ] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
lemma clear_qimage (h : ∀ z, (A z:ℚ) = d * Y z) (n : ℕ) {J : Type} [Fintype J]
    (U : J → Words (Grouped F n) → (Fin n → R) → ℤ)
    (V : J → ∀ i, Grouped F n i → Grouped D n i → ℤ)
    (x y : Words (Grouped F n)) :
    (images (coeffPow A n) (centerPow r n) (leavesPow w n) U V x y : ℚ) =
      (d:ℚ)^n * qimage F Y r w n U V x y := by
  simp only [images, qimage, Int.cast_sum, Int.cast_mul, Int.cast_prod, clear_qpow h, mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro z _
  ring

omit [DecidableEq Λ] [∀ i, Fintype (F i)] in
lemma clear_exact (hd : 0 < d) (h : ∀ z, (A z:ℚ) = d * Y z) (n : ℕ) (b : ℝ) :
    QExactBlock F Y r w n b ↔ ExactBlock F A r w n b := by
  constructor
  · rintro ⟨J,iJ,hJ,hb,U,V,hxy⟩
    refine ⟨J,iJ,hJ,hb,fun j x z => U j x z / (d:ℚ)^n,V,?_⟩
    intro x y
    rw [hxy]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro z _
    rw [clear_qpow h, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  · rintro ⟨J,iJ,hJ,hb,U,V,hxy⟩
    refine ⟨J,iJ,hJ,hb,fun j x z => U j x z * (d:ℚ)^n,V,?_⟩
    intro x y
    rw [hxy]
    simp only [clear_qpow h, mul_assoc]

omit [DecidableEq Λ] [∀ i, Fintype (F i)] in
lemma clear_modular (hd : 0 < d) (h : ∀ z, (A z:ℚ) = d * Y z) (n c H : ℕ) (b : ℝ) :
    QModularBlock F Y r w n c H b →
    ModularBlock F A r w n c H b ((d:ℚ)^n * 2^((Fintype.card Λ+1)*H*n)) := by
  rintro ⟨j,hj,hb,U,V,Z,L,hu,hv,hxy,he⟩
  refine ⟨j,hj,hb,U,V,Z,L,hu,hv,?_,he⟩
  intro x y
  rw [clear_qimage F r w h, mul_div_mul_left _ _ (by positivity)]
  exact hxy x y

/-- The hard implication with arbitrary rational input and all real
copy exponents. The denominator is common only at power one. -/
theorem qstar_rate [∀ i, Nonempty (F i)] (γ : ℝ)
    (hm : QModularRate F Y r w γ) : QExactRate F Y r w γ := by
  obtain ⟨d,hd,A,h⟩ := integerize Y
  have h' : ModularRate F A r w γ
      (fun n H => (d:ℚ)^n * 2^((Fintype.card Λ+1)*H*n)) := by
    intro ε hε c hc
    obtain ⟨H,hH⟩ := hm ε hε c hc
    refine ⟨H,?_⟩
    filter_upwards [hH] with n hn
    exact clear_modular F r w hd h n c H _ hn
  intro ε hε
  filter_upwards [star_rate_div F A r w γ _ h' ε hε] with n hn
  exact (clear_exact F r w hd h n _).mpr hn

end Orchard.Cover
