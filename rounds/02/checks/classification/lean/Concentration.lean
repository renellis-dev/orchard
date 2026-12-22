import Kappa
/- Stability against arbitrary new predictions when the reference
   composition can change. Only the two largest masses are needed here. -/
namespace Orchard.Agreement
open Finset
variable {ι 𝕜 : Type*} [Fintype ι] [Nonempty ι]
variable [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- A two-prefix bound. A and C are caps for single coordinates
of a and b, respectively. B caps any pair of distinct a coordinates. -/
theorem two_prefix {a b : ι → 𝕜} {A B C N : 𝕜}
    (h₁ : ∀ i, a i ≤ A) (h₂ : ∀ i j, i ≠ j → a i + a j ≤ B)
    (hb : ∀ i, 0 ≤ b i) (h₃ : ∀ i, b i ≤ C) (ht : ∑ i, b i = N)
    (hc : C ≤ N) (hl : N ≤ 2*C) :
    ∑ i, a i*b i ≤ (2*C-N)*A + (N-C)*B := by
  classical
  obtain ⟨i,hi,hm⟩ := exists_max_image univ a univ_nonempty
  let z := min (a i) (B - a i)
  have hz : z ≤ a i := min_le_left _ _
  have hz' : z ≤ B - a i := min_le_right _ _
  have hh : ∑ j ∈ univ.erase i, a j*b j ≤ z * ∑ j ∈ univ.erase i, b j := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro j hj
    apply mul_le_mul_of_nonneg_right _ (hb j)
    apply le_min (hm _ (mem_of_mem_erase hj))
    have hh' := h₂ j i (mem_erase.mp hj).1
    linarith
  rw [← sum_erase_add _ _ hi]
  rw [sum_erase_eq_sub (f:=b) hi,ht] at hh
  linarith only [hh,mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr (h₃ i)),
    mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hz'),
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (h₁ i))]

omit [Nonempty ι] in
/-- The total mass of positive changes equals total variation for
    equal totals. This one-sided formulation does not need that equality. -/
theorem changed_prefix {a x : ι → 𝕜} {X Y t : 𝕜}
    (hx : ∀ i, x i ≤ X) (hy : ∀ i j, i ≠ j → x i + x j ≤ Y)
    (ht : ∑ i, max (a i - x i) 0 ≤ t) :
    (∀ i, a i ≤ X+t) ∧ (∀ i j, i ≠ j → a i + a j ≤ Y+t) := by
  classical
  let f (i : ι) := max (a i - x i) 0
  have h0 (i : ι) : 0 ≤ f i := le_max_right _ _
  have h1 (i : ι) : a i - x i ≤ f i := le_max_left _ _
  change ∑ i, f i ≤ t at ht
  constructor
  · intro i
    have h : f i ≤ ∑ j, f j := single_le_sum (fun j _ => h0 j) (mem_univ i)
    linarith only [h,h1 i,hx i,ht]
  · intro i j h
    have h' : ∑ u ∈ ({i,j} : Finset ι), f u ≤ ∑ u, f u :=
      sum_le_univ_sum_of_nonneg h0
    rw [sum_pair h] at h'
    linarith only [h',h1 i,h1 j,hy i j h,ht]

theorem stability_two {d x : ι → 𝕜} {q : ι → ι → 𝕜} {X Y t C N : 𝕜}
    (hd : ∀ i, 0 ≤ d i) (hq : ∀ i j, 0 ≤ q i j)
    (hx : ∀ i, x i ≤ X) (hy : ∀ i j, i ≠ j → x i + x j ≤ Y)
    (ht : ∑ i, max (d i + out q i - x i) 0 ≤ t)
    (hn : mass d + err q = N) (hc : X+t+err q ≤ C)
    (hnc : C ≤ N) (hl : N ≤ 2*C) :
    dot d q ≤ (2*C-N)*(X+t) + (N-C)*(Y+t) := by
  obtain ⟨h1,h2⟩ := changed_prefix (a:=fun i => d i + out q i) hx hy ht
  refine two_prefix h1 h2 (b:=fun i => d i + inc q i)
    (fun i => add_nonneg (hd i) (inc_nonneg hq i)) ?_ ?_ hnc hl
  · intro i
    have hi : inc q i ≤ ∑ j, inc q j :=
      single_le_sum (fun j _ => inc_nonneg hq j) (mem_univ i)
    rw [total_in] at hi
    have h : d i + out q i ≤ X + t := h1 i
    change d i + inc q i ≤ C
    linarith only [h,hc,hi,out_nonneg hq i]
  · rw [sum_add_distrib,total_in]
    exact hn

/-- The unique integer diagonal allowed by rounding 62.07 percent
at N=3338 (ties included). The natural inequalities are cross products. -/
theorem unique_trace (D : ℕ) (lo : 62065*3338 ≤ D*100000)
    (hi : D*100000 ≤ 62075*3338) : D = 2072 := by
  omega

/-- A margin obstruction at 52 reference edits, with no assumption
on the new predicted counts. The printed kappa interval is closed. -/
theorem impossible52 {d x : ι → 𝕜} {q : ι → ι → 𝕜} {D : ℕ}
    (hd : ∀ i, 0 ≤ d i) (hq : ∀ i j, 0 ≤ q i j)
    (hx : ∀ i, x i ≤ 1084) (hy : ∀ i j, i ≠ j → x i + x j ≤ 2089)
    (ht : ∑ i, max (d i + out q i - x i) 0 ≤ 52)
    (hn : mass d + err q = 3338) (hD : mass d = D)
    (lo : 62065*3338 ≤ D*100000) (hi : D*100000 ≤ 62075*3338) :
    4344115/10000000 < kappa (mass d) (err q) (dot d q) := by
  have h : mass d = 2072 := by rw [hD, unique_trace D lo hi]; norm_num
  have he : err q = 1266 := by linarith only [h,hn]
  have hb := stability_two (C:=2402) hd hq hx hy ht hn
    (by linarith only [he]) (by norm_num) (by norm_num)
  have aux : dot d q ≤ 3669352 := by linarith only [hb]
  unfold kappa
  rw [h,he,lt_div_iff₀ (by linarith only [aux])]
  linarith only [aux]

end Orchard.Agreement
