import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Note R. Exact identities at a full-rank first marginal and the
deduction for either orientation of the other two legs. Spectral input
and the rectangular rank upper bound are separate hypotheses. -/
namespace Orchard.LongCut
open Finset Real
noncomputable section

def bits (x : ℝ) : ℝ := Real.log x / Real.log 2

variable {I : Type}

def entropy (s : Finset I) (p : I → ℝ) : ℝ :=
  ∑ i ∈ s, -(p i * bits (p i))

lemma masses_sum (s : Finset I) (m : I → ℝ) (T : ℝ)
    (h : ∑ i ∈ s, m i = T) (hp : T ≠ 0) :
    ∑ i ∈ s, m i / T = 1 := by
  simp only [div_eq_mul_inv,← sum_mul,h,mul_inv_cancel₀ hp]

/-- Zeros occur at both ends of an antidiagonal when a count exceeds
the size of its half. Their contributions are exactly zero. -/
lemma entropy_product (s : Finset I) (a b : I → ℝ) (T : ℝ)
    (h : ∑ i ∈ s, a i * b i = T) (hp : T ≠ 0) :
    entropy s (fun i => a i * b i/T) +
      (∑ i ∈ s, a i*b i/T * (bits (a i) + bits (b i))) = bits T := by
  have hnorm := masses_sum s (fun i => a i*b i) T h hp
  have eq : (∑ i ∈ s, a i*b i/T * bits T) = bits T := by
    rw [← sum_mul,hnorm,one_mul]
  refine Eq.trans ?_ eq
  unfold entropy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases ha : a i = 0
  · simp [ha]
  by_cases hb : b i = 0
  · simp [hb]
  unfold bits
  rw [Real.log_div (mul_ne_zero ha hb) hp,Real.log_mul ha hb]
  ring

/-- The exact parent count and the sum of the expected two child
log counts in (12), with arbitrary half sizes m and n. -/
theorem hypergeom (m n i : ℕ) (hi : i ≤ m+n) :
    let s := Finset.antidiagonal i
    let count := fun r : ℕ × ℕ => (m.choose r.1 : ℝ)*(n.choose r.2 : ℝ)
    let total := ((m+n).choose i : ℝ)
    entropy s (fun r => count r/total) +
      (∑ r ∈ s, count r/total * (bits (m.choose r.1) + bits (n.choose r.2))) =
      bits total := by
  have hv : (∑ r ∈ Finset.antidiagonal i,
      (m.choose r.1 : ℝ)*(n.choose r.2 : ℝ)) = ((m+n).choose i : ℝ) := by
    exact_mod_cast (Nat.add_choose_eq m n i).symm
  have hp : ((m+n).choose i : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  exact entropy_product _ (fun r : ℕ × ℕ => (m.choose r.1 : ℝ))
    (fun r => (n.choose r.2 : ℝ)) _ hv hp

theorem binomial_root (n : ℕ) :
    let s := range (n+1)
    let p := fun i => (n.choose i : ℝ) / (2:ℝ)^n
    entropy s p + ∑ i ∈ s, p i * bits (n.choose i) = n := by
  have hv : (∑ i ∈ range (n+1), (n.choose i : ℝ) * 1) = (2:ℝ)^n := by
    simp only [mul_one]
    exact_mod_cast Nat.sum_range_choose n
  have eq := entropy_product (range (n+1)) (fun i => (n.choose i : ℝ))
    (fun _ => 1) ((2:ℝ)^n) hv (by positivity)
  have h₂ := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hpow : bits ((2:ℝ)^n) = n := by
    unfold bits
    rw [Real.log_pow,mul_div_cancel_right₀ _ h₂.ne']
  have h1 : bits 1 = 0 := by simp [bits]
  simpa only [h1,hpow,add_zero,mul_one] using eq
structure Price where
  x : ℝ
  y : ℝ
  z : ℝ
  xpos : 0 ≤ x
  -- The one rectangular upper bound in (5).
  edge : (y+z)/2+x/4 ≤ 1

def mid (p : Price) : ℝ := (p.y+p.z)/2
def inc (x y z d : ℝ) : ℝ := (y+z+2*d-3*x)/4
def gain (p : Price) (x y z d : ℝ) : ℝ :=
    (1-p.x)*x + (1-mid p)*(y+z) + (p.x+p.y+p.z-2)*d
def Gives (p : Price) (total J value : ℝ) : Prop :=
   total * mid p + J*p.x ≤ value

/-- Lower bound for one increment; d denotes the entropy in any
one chosen orientation. Only the displayed triangle condition enters. -/
lemma gain_step (p : Price) (x y z d : ℝ) (h : 2*d ≤ x+y+z) :
    Gives p x (inc x y z d) (gain p x y z d) := by
  let R := x+y+z-2*d
  have hr : 0 ≤ R := sub_nonneg.mpr h
  have aux : 0 ≤ R * (1-((p.y+p.z)/2+p.x/4)) :=
    mul_nonneg hr (sub_nonneg.mpr p.edge)
  unfold R at aux
  unfold Gives gain mid inc
  linarith only [aux]

lemma combine (p : Price) (t j v t' j' v' : ℝ)
    (h : Gives p t j v) (h' : Gives p t' j' v') :
    Gives p (t+t') (j+j') (v+v') := by
  unfold Gives at *
  linarith

/-- Any distribution of child costs and the exact marginal identity
propagate the saturated cut. The price recursion is Q (3) averaged
over the two inputs. No claim of a formal proof of Q (3) is made. -/
theorem recurse (p : Price) (s : Finset I) (q t j v : I → ℝ)
    (x y z d total value : ℝ)
    (hn : ∀ i ∈ s, 0 ≤ q i)
    (hv : ∀ i ∈ s, Gives p (t i) (j i) (v i))
    (ht : 2*d ≤ x+y+z)
    (he : x + ∑ i ∈ s, q i*t i = total)
    (hp : gain p x y z d + ∑ i ∈ s, q i*v i ≤ value) :
    Gives p total (inc x y z d + ∑ i ∈ s, q i*j i) value := by
  have hc : Gives p (∑ i ∈ s, q i*t i)
      (∑ i ∈ s, q i*j i) (∑ i ∈ s, q i*v i) := by
    unfold Gives
    rw [sum_mul,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_assoc,mul_assoc,← mul_add]
    exact mul_le_mul_of_nonneg_left (hv i hi) (hn i hi)
  rw [← he]
  exact le_trans (combine p _ _ _ _ _ _ (gain_step p x y z d ht) hc) hp

theorem endpoint (p : Price) {n j val k : ℝ} (hn : 0 < n)
    (h : Gives p n j (n*val)) (hk : n*k ≤ 2*j) :
    p.y+p.z+k*p.x ≤ 2*val := by
  unfold Gives mid at h
  apply le_of_mul_le_mul_left _ hn
  linarith only [h,mul_le_mul_of_nonneg_right hk p.xpos]

theorem two_positions (p : Price) (val : ℝ)
    (h : 1/2 + 3/4*(p.y+p.z) + 1/4*p.x ≤ 2*val) :
    p.y+p.z+3/8*p.x ≤ 2*val := by
  linarith only [h,p.edge]

theorem long_sides (p : Price) (val a b c k : ℝ) (hb : 0 ≤ b) (hab : b ≤ a)
    (h : p.y+p.z+k*p.x ≤ 2*val) (hw : p.y ≤ val) (hc : c ≤ k*b) :
    a*p.y+b*p.z+c*p.x ≤ (a+b)*val := by
  linarith only [mul_le_mul_of_nonneg_left h hb,
    mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hab),
    mul_le_mul_of_nonneg_right hc p.xpos]

end
end Orchard.LongCut
