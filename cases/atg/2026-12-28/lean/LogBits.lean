import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
/-! Correctness of directed logarithms by fixed-point squaring for notes Q and R.
The word stores the bits in most-significant-first order, with a one for
a halving, a zero otherwise. The proof does not rely on a rounding model
for floating-point arithmetic. -/
namespace Orchard.LogBits
open Real
noncomputable section

def word (M : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, y =>
    let a := y*y/M
    if 2*M ≤ a then 2^n + word M n (a/2) else word M n a

/-- Positive denominators and directed division maintain a lower
bound at the next mantissa. -/
lemma div_log {x b : ℕ} (hb : 0 < b) (h : 0 < x/b) :
    Real.log (↑(x/b) : ℝ) + Real.log (b : ℝ) ≤ Real.log (x : ℝ) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  exact_mod_cast Nat.div_mul_le_self x b

lemma word_lower {M : ℕ} (hm : 0 < M) (n y : ℕ) (hy : M ≤ y) :
    (word M n y : ℝ) * Real.log 2 + (2:ℝ)^n * Real.log M ≤
       (2:ℝ)^n * Real.log y := by
  induction n generalizing y with
  | zero =>
    have hlog := Real.log_le_log (show (0:ℝ) < M by positivity)
      (show (M:ℝ) ≤ y by exact_mod_cast hy)
    simpa [word] using hlog
  | succ n ih =>
    have hp := lt_of_lt_of_le hm hy
    have ha : M ≤ y*y/M := (Nat.le_div_iff_mul_le hm).2 (Nat.mul_le_mul hy hy)
    have hl := div_log hm (hm.trans_le ha)
    rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at hl
    have hbig := mul_le_mul_of_nonneg_left hl (show 0 ≤ (2:ℝ)^n by positivity)
    rw [word,pow_succ]
    split
    · rename_i ht
      have hhalf : M ≤ y*y/M/2 :=
        (Nat.le_div_iff_mul_le (show 0 < 2 by decide)).2 (by rwa [Nat.mul_comm M])
      have hd := div_log (show 0 < 2 by decide) (hm.trans_le hhalf)
      rw [Nat.cast_ofNat] at hd
      push_cast
      linarith only [ih (y*y/M/2) hhalf,hbig,
        mul_le_mul_of_nonneg_left hd (show 0 ≤ (2:ℝ)^n by positivity)]
    · linarith only [ih (y*y/M) ha,hbig]

/-- A bound on any ratio at least one. No need for an upper bound
on the starting integer, which also avoids an off-by-one case. -/
lemma ratio {M a b : ℕ} (hm : 0 < M) (hb : 0 < b)
    (hab : b ≤ a) (n : ℕ) :
    (word M n (M*a/b) : ℝ) * Real.log 2 ≤
      (2:ℝ)^n * (Real.log a - Real.log b) := by
  have hp := hb.trans_le hab
  have hM : M ≤ M*a/b := (Nat.le_div_iff_mul_le hb).2 (Nat.mul_le_mul_left M hab)
  have h := div_log hb (hm.trans_le hM)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h
  linarith only [word_lower hm n (M*a/b) hM,
    mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^n by positivity)]
def bits (a : ℕ) := Real.log (a:ℝ) / Real.log 2

def left (M n e a : ℕ) := e*2^n + word M n (M*a/2^e)

def complement (M n e a : ℕ) := word M n (M*2^e/a)

theorem lower {M a : ℕ} (hm : 0 < M) (n e : ℕ) (he : 2^e ≤ a) :
    (left M n e a : ℝ) ≤ (2:ℝ)^n * bits a := by
  have h := ratio hm (show 0 < 2^e by positivity) he n
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  rw [bits,← mul_div_assoc,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  unfold left
  push_cast
  linarith only [h]

theorem upper {M a : ℕ} (hm : 0 < M) (ha : 0 < a)
    (n e : ℕ) (he : a ≤ 2^e) :
    (2:ℝ)^n * bits a ≤ (e:ℝ) * 2^n - (complement M n e a : ℝ) := by
  have h := ratio hm ha he n
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  rw [bits,← mul_div_assoc,div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
  unfold complement
  linarith only [h]

theorem exact_power (e : ℕ) : bits (2^e) = (e:ℝ) := by
  unfold bits
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

def factorA : ℕ → ℕ := fun i => [32,31,26,22,19][i]?.getD 0
def factorB : ℕ → ℕ := fun i => [14,31,22,7,1][i]?.getD 0

def cells := (List.range 5).flatMap fun i =>
  (List.range (5-i)).map fun j => (i,j,4-i-j)

def mass (x : ℕ × ℕ × ℕ) := factorA x.1 * factorB x.2.1 * factorB x.2.2
def tally (g : ℕ × ℕ × ℕ → ℕ) (i : ℕ) :=
  ((cells.filter fun x => g x == i).map mass).sum
def axis (g : ℕ × ℕ × ℕ → ℕ) := (List.range 5).map (tally g)
def shape (x : ℕ × ℕ × ℕ) := x.1^2+x.2.1^2+x.2.2^2

set_option maxRecDepth 4096 in
theorem root_counts :
    cells.length = 15 ∧ (cells.map mass).sum = 142454 ∧
    axis (fun x => x.1) = [30272,48360,41002,19096,3724] ∧
    axis (fun x => x.2.1) = [24766,62620,44638,9982,448] ∧
    axis (fun x => x.2.2) = [24766,62620,44638,9982,448] ∧
    [16,10,8,6].map (tally shape) = [4620,39060,31504,67270] := by
  decide +kernel

/-- Q, (7) and (8), after grouping the 15 root cells by counts.
The definition uses actual logarithms, with no decimal approximation. -/
def shortScore : ℝ :=
  (142454 * bits 142454 -
    (30272 * bits 30272 + 48360 * bits 48360 + 41002 * bits 41002 +
     19096 * bits 19096 + 3724 * bits 3724 +
     24766 * bits 24766 + 62620 * bits 62620 + 44638 * bits 44638 +
     9982 * bits 9982 + 448 * bits 448) / 2 +
    39060 * (3/2) + 31504 * (3/4 * bits 6) +
    67270 * (2 + bits 100/2 - (41 * bits 41 + 59 * bits 59)/200 - 41/400)) /
    (9*142454)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem short_bound : (43111061:ℝ)/100000000 < shortScore := by
  have hm : (0:ℕ) < 2^128 := by decide
  have e0 : left (2^128) 58 17 142454 = 4934543413844929288 := by decide +kernel
  have b0 := lower hm 58 17 (show 2^17 ≤ 142454 by decide)
  rw [e0] at b0
  have e1 : left (2^128) 58 6 100 = 1914961168676647263 := by decide +kernel
  have b1 := lower hm 58 6 (show 2^6 ≤ 100 by decide)
  rw [e1] at b1
  have e2 : left (2^128) 58 2 6 = 745064713920928286 := by decide +kernel
  have b2 := lower hm 58 2 (show 2^2 ≤ 6 by decide)
  rw [e2] at b2
  have e3 : complement (2^128) 58 6 41 = 185173027366842906 := by decide +kernel
  have b3 := upper hm (show 0 < 41 by decide) 58 6 (by decide)
  rw [e3] at b3
  have e4 : complement (2^128) 58 6 59 = 33825838026454361 := by decide +kernel
  have b4 := upper hm (show 0 < 59 by decide) 58 6 (by decide)
  rw [e4] at b4
  have e5 : complement (2^128) 58 15 30272 = 32945777307890949 := by decide +kernel
  have b5 := upper hm (show 0 < 30272 by decide) 58 15 (by decide)
  rw [e5] at b5
  have e6 : complement (2^128) 58 16 48360 = 126381346057651554 := by decide +kernel
  have b6 := upper hm (show 0 < 48360 by decide) 58 16 (by decide)
  rw [e6] at b6
  have e7 : complement (2^128) 58 16 41002 = 195014752044966130 := by decide +kernel
  have b7 := upper hm (show 0 < 41002 by decide) 58 16 (by decide)
  rw [e7] at b7
  have e8 : complement (2^128) 58 15 19096 = 224536405861333582 := by decide +kernel
  have b8 := upper hm (show 0 < 19096 by decide) 58 15 (by decide)
  rw [e8] at b8
  have e9 : complement (2^128) 58 12 3724 = 39592086100021973 := by decide +kernel
  have b9 := upper hm (show 0 < 3724 by decide) 58 12 (by decide)
  rw [e9] at b9
  have e10 : complement (2^128) 58 15 24766 = 116423957721702589 := by decide +kernel
  have b10 := upper hm (show 0 < 24766 by decide) 58 15 (by decide)
  rw [e10] at b10
  have e11 : complement (2^128) 58 16 62620 = 18926391693924831 := by decide +kernel
  have b11 := upper hm (show 0 < 62620 by decide) 58 16 (by decide)
  rw [e11] at b11
  have e12 : complement (2^128) 58 16 44638 = 159684018599587702 := by decide +kernel
  have b12 := upper hm (show 0 < 44638 by decide) 58 16 (by decide)
  rw [e12] at b12
  have e13 : complement (2^128) 58 14 9982 = 206052094584112754 := by decide +kernel
  have b13 := upper hm (show 0 < 9982 by decide) 58 14 (by decide)
  rw [e13] at b13
  have e14 : complement (2^128) 58 9 448 = 55526163279112595 := by decide +kernel
  have b14 := upper hm (show 0 < 448 by decide) 58 9 (by decide)
  rw [e14] at b14
  unfold shortScore
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14
  linarith only [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14]

end
end Orchard.LogBits
