import StarTensor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Input coefficients are given by a finite integral list. At power n the
input list consists of all n-tuples, with coefficients multiplied. The star
center and all leaf coordinates are grouped by sites. Exact copy indices
may be any finite set, with arbitrary rational maps on each site. -/
open Filter Finset
noncomputable section
namespace Orchard.Cover

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (F : Λ → Type) [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {C R : Type} [Fintype C] {D : Λ → Type}
    (Y : C → ℤ) (r : C → R) (w : C → Words D)

abbrev Grouped (A : Λ → Type) (n : ℕ) (i : Λ) := Fin n → A i

def coeffPow (n : ℕ) (z : Fin n → C) : ℤ := ∏ p, Y (z p)
def centerPow (n : ℕ) (z : Fin n → C) : Fin n → R := fun p => r (z p)
def leavesPow (n : ℕ) (z : Fin n → C) : Words (Grouped D n) :=
  fun i p => w (z p) i

/-- Power n at precision c. Every local matrix is given by an integer
numerator divided by 2^(h*n). Both errors act simultaneously. -/
def ModularBlock (n c h : ℕ) (b : ℝ)
    (d : ℚ := (2:ℚ)^((Fintype.card Λ+1)*h*n)) : Prop :=
  ∃ j : ℕ, 0 < j ∧ (j : ℝ) ≤ b ∧
  ∃ (U : Fin j → Words (Grouped F n) → (Fin n → R) → ℤ)
    (V : Fin j → ∀ i, Grouped F n i → Grouped D n i → ℤ)
    (Z : Words (Grouped F n) → Words (Grouped F n) → ℤ)
    (L : Words (Grouped F n) → Words (Grouped F n) → ℚ),
    (∀ l x z, |U l x z| ≤ (2:ℤ)^(2*h*n)) ∧
    (∀ l i x z, |V l i x z| ≤ (2:ℤ)^(2*h*n)) ∧
    (∀ x y, (if x=y then (1:ℚ) else 0) =
       (images (coeffPow Y n) (centerPow r n) (leavesPow w n) U V x y:ℚ) / d + (2:ℚ)^(c*n)*(Z x y:ℚ) + L x y) ∧
    (∀ x y, |L x y| ≤ 1/(2:ℚ)^(c*n))

/-- Exact equality in every coordinate of the star at the identical power. -/
def ExactBlock (n : ℕ) (b : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J), 0 < Fintype.card J ∧ (Fintype.card J:ℝ) ≤ b ∧
  ∃ (A : J → Words (Grouped F n) → (Fin n → R) → ℚ)
    (T : J → ∀ i, Grouped F n i → Grouped D n i → ℚ),
    ∀ x y : Words (Grouped F n), (if x=y then (1:ℚ) else 0) =
      ∑ j : J, ∑ z : Fin n → C,
        A j x (centerPow r n z) * coeffPow Y n z *
           ∏ i, T j i (y i) (leavesPow w n z i)

def ModularRate (γ : ℝ)
    (d : ℕ → ℕ → ℚ := fun n h => (2:ℚ)^((Fintype.card Λ+1)*h*n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ c : ℕ, 0 < c → ∃ h : ℕ, ∀ᶠ n : ℕ in atTop,
    ModularBlock F Y r w n c h ((2:ℝ)^((γ+ε)*n)) (d n h)

def ExactRate (γ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ExactBlock F Y r w n ((2:ℝ)^((γ+ε)*n))

lemma linear_slack (a t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, (((a*n+1)*t:ℕ):ℝ) ≤ (2:ℝ)^(δ*n) := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1
    (Real.one_lt_rpow (by norm_num : (1:ℝ)<2) hδ)
  have h' := (h.const_mul (((a:ℝ)+1)*t)).eventually_lt_const
    (by simp : ((a:ℝ)+1)*t*0 < 1)
  filter_upwards [h', eventually_ge_atTop 1] with n hn hn1
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  rw [pow_one, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hn
  rw [Real.rpow_mul_natCast (by norm_num)]
  push_cast
  apply le_trans _ hn.le
  rw [mul_right_comm ((a:ℝ)+1), add_mul (a:ℝ) 1, one_mul]
  exact mul_le_mul_of_nonneg_right (add_le_add_left hn' _) (by positivity)

lemma integral_ceiling {γ : ℝ} {g n j : ℕ} (hg : γ ≤ g)
    (hj : (j:ℝ) ≤ (2:ℝ)^(γ*n)) : j ≤ 2^(g*n) := by
  have h' : (j:ℝ) ≤ (2:ℝ)^((g:ℝ)*n) :=
    hj.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right hg (by positivity)))
  rw [← Nat.cast_mul,Real.rpow_natCast] at h'
  exact_mod_cast h'

lemma list_height : ∃ m : ℕ, ∀ n : ℕ, ∀ z : Fin n → C,
    |coeffPow Y n z| ≤ (2:ℤ)^(m*n) := by
  let m := ∑ x, (Y x).natAbs
  have h (x : C) : |Y x| ≤ (2:ℤ)^m := by
    have hh : (Y x).natAbs ≤ m :=
      Finset.single_le_sum (f:=fun i => (Y i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have h2 := hh.trans Nat.lt_two_pow_self.le
    rw [← Int.natCast_natAbs]
    exact_mod_cast h2
  refine ⟨m,fun n z => ?_⟩
  unfold coeffPow
  rw [abs_prod,pow_mul]
  apply le_trans (Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun x _ => h (z x)))
  simp

omit [∀ i, DecidableEq (F i)] in
lemma grouped_size {a : ℕ} (ha : Fintype.card (Words F) ≤ 2^a)
    (n : ℕ) : Fintype.card (Words (Grouped F n)) ≤ 2^(a*n) := by
  unfold Words Grouped at *
  rw [Fintype.card_pi] at *
  simp only [Fintype.card_pi_const, Finset.prod_pow, pow_mul]
  exact Nat.pow_le_pow_left ha n
/-- Modular feasibility at a copy exponent implies exact feasibility at
that same exponent. The input tensor is arbitrary. No slope for the heights
of the resulting exact maps is assumed or claimed. -/
theorem star_rate_div [∀ i, Nonempty (F i)] (γ : ℝ)
    (d : ℕ → ℕ → ℚ) (hm : ModularRate F Y r w γ d) : ExactRate F Y r w γ := by
  classical
  intro ε hε
  have hδ : 0 < ε/2 := by positivity
  let a := Fintype.card (Words F)
  let f := Fintype.card C
  obtain ⟨h,hmod⟩ := hm (ε/2) hδ (a+1) (by omega)
  obtain ⟨g,hg⟩ := exists_nat_ge (γ+ε/2)
  obtain ⟨m,hy⟩ := list_height Y
  let t := a+(2*(Fintype.card Λ+1)*h+g+f+m)+3
  filter_upwards [hmod, linear_slack a t hδ, eventually_gt_atTop 0] with n hb hcost hn
  obtain ⟨j,hj,hjr,U,V,Z,L,hu,hv,hid,he⟩ := hb
  have hN : Fintype.card (Words (Grouped F n)) ≤ 2^(a*n) :=
    grouped_size F Nat.lt_two_pow_self.le n
  have hJ : Fintype.card (Fin j) ≤ 2^(g*n) := by
    rw [Fintype.card_fin]
    exact integral_ceiling hg hjr
  have hC : Fintype.card (Fin n → C) ≤ 2^(f*n) := by
    rw [Fintype.card_pi_const, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
  obtain ⟨s,hs,A,T,hxy⟩ := exponential_recovery_div
    (coeffPow Y n) (centerPow r n) (leavesPow w n) U V Z L
    (hy n) hu hv hn le_rfl hN hJ hC (d n h) hid he
  let J := ↥s × Fin j
  have hc : Fintype.card J = s.card * j := by
    simp only [J,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  have hs0 : 0 < s.card := by
    by_contra! bad
    have h0 : IsEmpty ↥s := Fintype.card_eq_zero_iff.mp
      (by rw [Fintype.card_coe]; omega)
    let u : Words (Grouped F n) := fun i _ => Classical.arbitrary (F i)
    have h1 := hxy u u
    simp at h1
  refine ⟨J,inferInstance,hc.symm ▸ Nat.mul_pos hs0 hj,?_,
          (fun j => A j.1 j.2),(fun j => T j.1 j.2),?_⟩
  · rw [hc,Nat.cast_mul]
    have hs' : (s.card:ℝ) ≤ (2:ℝ)^((ε/2)*n) :=
      le_trans (by exact_mod_cast hs : (s.card:ℝ) ≤ (((a*n+1)*t:ℕ):ℝ)) hcost
    apply le_trans (mul_le_mul hs' hjr (by positivity) (by positivity))
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact le_of_eq (congrArg ((2:ℝ)^· : ℝ → ℝ) (by ring))
  · intro x y
    rw [Fintype.sum_prod_type]
    exact hxy x y

theorem star_rate [∀ i, Nonempty (F i)] (γ : ℝ)
    (hm : ModularRate F Y r w γ) : ExactRate F Y r w γ :=
  star_rate_div F Y r w γ _ hm

/-- The missing implication in Question 4.13 for the star target. -/
theorem star_preorder [∀ i, Nonempty (F i)] :
    ModularRate F Y r w 0 → ExactRate F Y r w 0 :=
  star_rate F Y r w 0

end Orchard.Cover
