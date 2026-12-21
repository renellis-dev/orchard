import Limit
import Unassisted
open Filter Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Readable

/-- Supremum at each fixed input count. No common label. -/
def PureScores (C : Bit → Bit → ℚ) (n : ℕ) : Set ℝ :=
  {z | ∃ M N : ℕ, 0<M ∧ 0<N ∧ Admits (copies n C) 1 M N ∧
    z = Real.logb 2 ((M:ℝ)*N) / n}

lemma cap (κ : ℚ) (hk : κ ≠ 0) (n : ℕ) (hn : 0 < n) :
    ∀ z ∈ PureScores (eto κ) n, z ≤ 2 := by
  rintro z ⟨M,N,hm,ht,h,e⟩
  have h0 : z ∈ Scores (eto κ) 0 := by
    exact ⟨n,1,M,N,hn,by decide,hm,ht,by simp,h,e⟩
  simpa using scores_cap (question_C11 κ hk) 0 z h0

lemma pure_score (κ : ℚ) (hκ : κ ≠ 0) (n k : ℕ) (hk : 1 ≤ k) (hn : size (39*k) ≤ n) :
    ∃ l : ℕ, k*n ≤ (k+1)*l ∧ 2*(l:ℝ)/n ∈ PureScores (eto κ) n := by
  obtain ⟨l,hl,h⟩ := unassisted_all κ hκ k hk n hn
  refine ⟨l,hl,2^l,2^l,by positivity,by positivity,h,?_⟩
  push_cast
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
  ring

theorem unassisted_limit (κ : ℚ) (hκ : κ ≠ 0) :
    Tendsto (fun n : ℕ => sSup (PureScores (eto κ) n)) atTop (𝓝 2) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < (2-a)/2 by linarith)
    filter_upwards [eventually_ge_atTop (size (39*(k+1))), eventually_ge_atTop 1] with n hn hp
    have pos : 0 < n := hp
    obtain ⟨l,hl,s⟩ := pure_score κ hκ n (k+1) (by omega) hn
    have bound := le_csSup (show BddAbove (PureScores (eto κ) n) from ⟨2,fun _ h =>
      cap κ hκ n pos _ h⟩) s
    apply lt_of_lt_of_le _ bound
    have p : 0 < (n : ℝ) := by exact_mod_cast pos
    have hk' := (div_lt_iff₀ (show 0 < (k:ℝ)+1 by positivity)).mp hk
    have goalh : a*((k:ℝ)+2) < 2*((k:ℝ)+1) := by nlinarith
    have t := mul_lt_mul_of_pos_right goalh p
    have hln : ((k:ℝ)+1)*n ≤ ((k:ℝ)+1+1)*l := by exact_mod_cast hl
    apply (lt_div_iff₀ p).mpr
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ (k:ℝ)+2 by positivity)
    nlinarith
  · intro b hb
    filter_upwards [eventually_ge_atTop (size (39*1)), eventually_ge_atTop 1] with n hn hp
    obtain ⟨l,_,s⟩ := pure_score κ hκ n 1 (by decide) hn
    exact lt_of_le_of_lt (csSup_le ⟨_,s⟩ (cap κ hκ n hp)) hb

#print axioms unassisted_limit
end Readable
