import Blocks

/- Single scalar rounding. Even a large exact decomposition has no
entrywise error accumulation. All leaf maps stay integral and only
one multiplier on the center is approximated. -/
open Filter Finset
noncomputable section
namespace Orchard.Cover

lemma round_scalar {T s b : ℕ} (hs : 0 < s) (hb : 0 < b) (h : s*b ≤ T) :
    ∃ k : ℕ, k ≤ T ∧ ∃ e : ℚ, |e| ≤ 1/(b:ℚ) ∧
       (1:ℚ) = k*s / (T:ℚ) + e := by
  have hp : 0 < T := lt_of_lt_of_le (Nat.mul_pos hs hb) h
  let k := T / s
  let r := T % s
  refine ⟨k,Nat.div_le_self _ _,(r:ℚ)/T,?_,?_⟩
  · rw [abs_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have hr : r ≤ s := (Nat.mod_lt T hs).le
    exact_mod_cast (Nat.mul_le_mul_right b hr).trans h
  · rw [← add_div, eq_div_iff (by positivity), one_mul]
    have hsum : T = k*s + r := by
      rw [Nat.mul_comm k]
      exact (Nat.div_add_mod T s).symm
    exact_mod_cast hsum

lemma scalar_size {d a c h n s : ℕ} (hd : 0 < d) (hh : a+c ≤ h)
    (hs : s ≤ 2^(a*n)) : s*2^(c*n) ≤ d^n * 2^(h*n) := by
  apply le_trans (Nat.mul_le_mul_right _ hs)
  rw [← pow_add,← Nat.add_mul]
  apply le_trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_right n hh))
  exact Nat.le_mul_of_pos_left _ (pow_pos hd _)

lemma scaled_entry {d a h n k : ℕ} {z : ℤ} (hh : d+a ≤ h)
    (hk : k ≤ d^n * 2^(h*n)) (hz : |z| ≤ (2:ℤ)^(a*n)) :
    |(k:ℤ)*z| ≤ (2:ℤ)^(2*h*n) := by
  have hda : d^n * 2^(a*n) ≤ 2^(h*n) := by
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=d)).le n))
    rw [← pow_mul,← pow_add,← Nat.add_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right n hh)
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ k)]
  apply le_trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have ht : k * 2^(a*n) ≤ 2^(2*h*n) := by
    apply le_trans (Nat.mul_le_mul_right _ hk)
    rw [mul_comm (d^n), mul_assoc, two_mul, Nat.add_mul, pow_add]
    exact Nat.mul_le_mul_left _ hda
  exact_mod_cast ht

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (F : Λ → Type) [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {C R : Type} [Fintype C] {D : Λ → Type}
    {Y : C → ℚ} {A : C → ℤ} (r : C → R) (w : C → Words D)
    {d : ℕ}

omit [DecidableEq Λ] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
lemma rescale_sum {J K : Type} [Fintype J] [Fintype K] (p : K ≃ J)
    (Y₀ : C → ℤ) (k t : ℕ)
    (U : J → Words F → R → ℤ) (V : J → ∀ i, F i → D i → ℤ)
    (x y : Words F) :
    images Y₀ r w (fun j x z => (k:ℤ)*U (p j) x z)
      (fun j i x z => (t:ℤ)*V (p j) i x z) x y =
    (k:ℤ)*t^(Fintype.card Λ)*images Y₀ r w U V x y := by
  unfold images
  rw [← p.sum_comp (fun j => ∑ z, U j x (r z) * Y₀ z * ∏ i, V j i (y i) (w z i))]
  simp only [prod_mul_distrib, prod_const, card_univ, mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro z _
  ring
omit [DecidableEq Λ] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
lemma normalized_sum {J K : Type} [Fintype J] [Fintype K]
    (hd : 0 < d) (hA : ∀ z, (A z:ℚ) = d * Y z)
    (p : K ≃ J) (n k H : ℕ)
    (U : J → Words (Grouped F n) → (Fin n → R) → ℤ)
    (V : J → ∀ i, Grouped F n i → Grouped D n i → ℤ)
    (x y : Words (Grouped F n)) :
    qimage F Y r w n (fun j x z => (k:ℤ)*U (p j) x z)
      (fun j i x z => (2:ℤ)^(H*n)*V (p j) i x z) x y /
        (2:ℚ)^((Fintype.card Λ+1)*H*n) =
    (k:ℚ) * (images (coeffPow A n) (centerPow r n) (leavesPow w n) U V x y:ℚ) /
        ((d:ℚ)^n * 2^(H*n)) := by
  rw [← mul_div_mul_left _ _ (by positivity : (d:ℚ)^n ≠ 0), ← clear_qimage F r w hA]
  have hcast : (2:ℤ)^(H*n) = (↑((2:ℕ)^(H*n)):ℤ) := by norm_cast
  rw [hcast, rescale_sum (Grouped F n) (centerPow r n) (leavesPow w n) p]
  push_cast
  rw [show (Fintype.card Λ+1)*H*n = H*n*(Fintype.card Λ)+H*n by ring,
      pow_add, pow_mul (2:ℚ) (H*n) (Fintype.card Λ)]
  rw [mul_left_comm ((d:ℚ)^n), mul_comm (k:ℚ), mul_assoc,
      mul_div_mul_left _ _ (by positivity)]
omit [DecidableEq Λ] [∀ i, Fintype (F i)] in
theorem round_block (hd : 0 < d) (hA : ∀ z, (A z:ℚ) = d * Y z)
    {n a : ℕ} (c : ℕ) {b : ℝ} (h : BoundedExact F A r w n a b) :
    QModularBlock F Y r w n c (a+d+c) b := by
  classical
  obtain ⟨J,iJ,hJ,hb,s,hs,hs',U,V,hU,hV,hxy⟩ := h
  let H := a+d+c
  let p := (Fintype.equivFin J).symm
  have hh : a+c ≤ H := by unfold H; omega
  have hh' : d+a ≤ H := by unfold H; omega
  obtain ⟨k,hk,e,he,hke⟩ := round_scalar hs (by positivity) (scalar_size hd hh hs')
  push_cast at he hke
  refine ⟨Fintype.card J,hJ,hb, fun j x z => (k:ℤ)*U (p j) x z,
    fun j i x z => (2:ℤ)^(H*n)*V (p j) i x z, fun _ _ => 0,
    fun x y => if x=y then e else 0,?_,?_,?_,?_⟩
  · intro j x z
    exact scaled_entry hh' hk (hU (p j) x z)
  · intro j i x z
    have hl := scaled_entry (n:=n) (k:=2^(H*n)) hh'
      (Nat.le_mul_of_pos_left _ (pow_pos hd _)) (hV (p j) i x z)
    simpa using hl
  · intro x y
    rw [normalized_sum F r w hd hA p n k H U V, hxy]
    by_cases h : x=y
    · simpa [h] using hke
    · simp [h]
  · intro x y
    dsimp only
    split
    · exact he
    · rw [abs_zero]
      positivity

/-- At every positive precision the height rate can be fixed before the
power. No height assumption on the original rational exact maps. -/
theorem qstar_round [Fintype R] [∀ i, Fintype (D i)] (γ : ℝ)
    (hx : QExactRate F Y r w γ) : QModularRate F Y r w γ := by
  obtain ⟨d,hd,A,hA⟩ := integerize Y
  intro ε hε c _
  have hh : ∀ᶠ n : ℕ in atTop, ExactBlock F A r w n ((2:ℝ)^((γ+ε)*n)) := by
    filter_upwards [hx ε hε] with n hn
    exact (clear_exact F r w hd hA n _).mp hn
  obtain ⟨a,ha⟩ := uniform_block F A r w hh
  refine ⟨a+d+c,?_⟩
  filter_upwards [ha] with n hn
  exact round_block F r w hd hA c hn

/-- Equality of all feasible copy exponents for any rational supply
and the identity star, with arbitrary finite nonempty leaf alphabets. -/
theorem rational_star_rate_iff [∀ i, Nonempty (F i)] [Fintype R] [∀ i, Fintype (D i)]
    (Y : C → ℚ) (γ : ℝ) :
    QModularRate F Y r w γ ↔ QExactRate F Y r w γ :=
  ⟨qstar_rate F r w γ, qstar_round F r w γ⟩

/-- Eto Question 4.13 for the normalized star. -/
theorem rational_star_preorder_iff [∀ i, Nonempty (F i)] [Fintype R] [∀ i, Fintype (D i)]
    (Y : C → ℚ) :
    QModularRate F Y r w 0 ↔ QExactRate F Y r w 0 :=
  rational_star_rate_iff F r w Y 0

end Orchard.Cover
