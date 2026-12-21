import Rate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Topology.Order.MonotoneConvergence

open Filter Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Readable

/-- The feasible values of (log₂(MN))/n in §7.6, including all positive
integer n, M, N and all allowed numbers of direct copies. -/
def Scores (C : Bit → Bit → ℚ) (η : ℝ) : Set ℝ :=
  {z | ∃ n J M N : ℕ, 0<n ∧ 0<J ∧ 0<M ∧ 0<N ∧
    (J:ℝ) ≤ (2:ℝ) ^ (η*n) ∧ Admits (copies n C) J M N ∧
    z = Real.logb 2 ((M:ℝ)*N) / n}

lemma scores_cap {C : Bit → Bit → ℚ} (hc : RateTwo C) (η : ℝ) :
    ∀ z ∈ Scores C η, z ≤ 2+η := by
  rintro _ ⟨n,J,M,N,hn,hj,hm,hl,hη,hw,rfl⟩
  have b : (M:ℝ)*N ≤ (J:ℝ) * (2^n*2^n) := by exact_mod_cast hc.1 n J M N hw
  have g := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) b
  rw [Real.logb_mul (x:=(J:ℝ)) (by positivity) (by positivity),
      Real.logb_mul (x:=(2:ℝ)^n) (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one
      (by norm_num)] at g
  have t := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr hη
  apply (div_le_iff₀ (by positivity : (0:ℝ)<n)).mpr
  linarith

lemma scores_two {C : Bit → Bit → ℚ} (hc : RateTwo C) {η : ℝ} (hη : 0 < η) :
    2 ∈ Scores C η := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hη
  obtain ⟨n,J,hkn,hj,b,h⟩ := hc.2 (k+1) (by omega)
  have hn : 0 < n := by omega
  refine ⟨n,J,2^n,2^n,hn,hj,by positivity,by positivity,?_,h,?_⟩
  · have b' : (J:ℝ)^(k+1) ≤ (2:ℝ)^n := by exact_mod_cast b
    have g := Real.logb_le_logb_of_le (b:=2) (by norm_num) (by positivity) b'
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at g
    push_cast at g
    have t := (div_lt_iff₀ (show 0 < (k:ℝ)+1 by positivity)).mp hk
    have ev := mul_le_mul_of_nonneg_right t.le (by positivity : (0:ℝ) ≤ n)
    apply (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mp
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<(k:ℝ)+1)
    linarith
  · push_cast
    rw [Real.logb_mul (by positivity) (by positivity),Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    apply (eq_div_iff (by positivity : (n:ℝ) ≠ 0)).mpr
    ring

/-- The right-hand limit of the actual supremum in Eto, §7.6. -/
theorem rate_limit {C : Bit → Bit → ℚ} (hc : RateTwo C) :
    Tendsto (fun η : ℝ => sSup (Scores C η)) (𝓝[>] 0) (𝓝 2) := by
  have h0 : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun η : ℝ => 2+η) (𝓝[>] 0) (𝓝 2) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).add h0
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
  · filter_upwards [he] with η hη
    exact le_csSup ⟨2+η,fun _ hz => scores_cap hc η _ hz⟩ (scores_two hc hη)
  · filter_upwards [he] with η hη
    exact csSup_le ⟨2,scores_two hc hη⟩ (scores_cap hc η)

theorem eto_extraction_rate (κ : ℚ) (hκ : κ ≠ 0) :
    Tendsto (fun η : ℝ => sSup (Scores (eto κ) η)) (𝓝[>] 0) (𝓝 2) :=
  rate_limit (question_C11 κ hκ)

#print axioms eto_extraction_rate
end Readable
