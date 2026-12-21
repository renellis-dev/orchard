import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
Kronecker substitution with a proved coefficient bound.
Index 0 can denote a constant.  Quadratic terms use slots i + 32*j.
The only computational test below is equality of integers, with no rounding.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Orchard

abbrev Lin := List (ℕ × ℤ)
abbrev Quad := List (ℤ × Lin × Lin)

def cost : Lin → ℕ
  | [] => 0
  | (_,v) :: r => v.natAbs + cost r

def eval (f : ℕ → ℝ) : Lin → ℝ
  | [] => 0
  | (i,v) :: r => v * f i + eval f r

def radix : ℕ := 2^128

def atBase (k : ℕ) : Lin → ℤ
  | [] => 0
  | (i,v) :: r => v * ((radix ^ (k*i) : ℕ) : ℤ) + atBase k r

private def strip : Lin → Lin
  | [] => []
  | (0,_) :: r => strip r
  | (i+1,v) :: r => (i,v) :: strip r

private def digit : Lin → ℤ
  | [] => 0
  | (0,v) :: r => v + digit r
  | (_+1,_) :: r => digit r

private theorem digit_cost (l : Lin) : (digit l).natAbs + cost (strip l) ≤ cost l := by
  induction l with
  | nil => simp [digit, strip, cost]
  | cons p r ih =>
    rcases p with ⟨_|i,v⟩
    · simp only [digit, strip, cost]
      have := Int.natAbs_add_le v (digit r)
      omega
    · simp only [digit, strip, cost]
      omega

private theorem unroll (l : Lin) :
    atBase 1 l = digit l + (radix:ℤ) * atBase 1 (strip l) := by
  induction l with
  | nil => simp [digit, strip, atBase]
  | cons p r ih =>
    rcases p with ⟨_|i,v⟩
    · simp [digit, strip, atBase, ih]
      ring
    · simp only [digit, strip, atBase, one_mul, pow_succ, Nat.cast_mul, ih]
      ring

private theorem unrollReal (f : ℕ → ℝ) (l : Lin) :
    eval f l = (digit l:ℝ) * f 0 + eval (fun i => f (i+1)) (strip l) := by
  induction l with
  | nil => simp [digit, strip, eval]
  | cons p r ih =>
    rcases p with ⟨_|i,v⟩ <;> simp only [digit, strip, eval, Int.cast_add, ih] <;> ring

private theorem uniquenessAux (n : ℕ) (l : Lin) (f : ℕ → ℝ)
    (hn : ∀ p ∈ l, p.1 < n) (hc : cost l < radix)
    (hz : atBase 1 l = 0) : eval f l = 0 := by
  induction n generalizing l f with
  | zero =>
    cases l with
    | nil => rfl
    | cons p r => exact absurd (hn p (by simp)) (Nat.not_lt_zero _)
  | succ n ih =>
    have hh := digit_cost l
    rw [unroll] at hz
    have hd : digit l = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := (radix : ℤ))
      · exact ⟨-atBase 1 (strip l), by linarith⟩
      · rw [Int.natAbs_ofNat]
        omega
    rw [hd, zero_add] at hz
    have hz' := (mul_eq_zero.mp hz).resolve_left
      (show (radix:ℤ) ≠ 0 by exact_mod_cast (show radix ≠ 0 by decide +kernel))
    have hn' : ∀ p ∈ strip l, p.1 < n := by
      clear hh hc hz hd hz'
      induction l with
      | nil => simp [strip]
      | cons p r rec =>
        have hr := rec (fun x hx => hn x (List.mem_cons_of_mem _ hx))
        have hp := hn p (by simp)
        rcases p with ⟨_|i,v⟩
        · exact hr
        · simp only [strip, List.forall_mem_cons]
          exact ⟨Nat.lt_of_succ_lt_succ hp, hr⟩
    rw [unrollReal, hd, Int.cast_zero, zero_mul, zero_add]
    exact ih _ _ hn' (by omega) hz'

theorem uniqueness (l : Lin) (f : ℕ → ℝ) (hc : cost l < radix)
    (hz : atBase 1 l = 0) : eval f l = 0 := by
  apply uniquenessAux ((l.map Prod.fst).sum+1) _ _ _ hc hz
  intro p h
  have hp : p.1 ∈ l.map Prod.fst := List.mem_map.mpr ⟨p,h,rfl⟩
  generalize l.map Prod.fst = r at *
  induction r with
  | nil => simp at hp
  | cons x r ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp hp with h | h
    · omega
    · have := ih h
      omega

def scale (w : ℤ) (a : Lin) : Lin := a.map fun p => (p.1, w*p.2)

@[simp] theorem eval_add (x : ℕ → ℝ) (a b : Lin) :
    eval x (a ++ b) = eval x a + eval x b := by
  induction a with
  | nil => simp [eval]
  | cons p r ih => cases p; simp [eval, ih, add_assoc]

@[simp] theorem eval_scale (x : ℕ → ℝ) (w : ℤ) (a : Lin) :
    eval x (scale w a) = (w:ℝ) * eval x a := by
  induction a with
  | nil => simp [eval, scale]
  | cons p r ih =>
    rcases p with ⟨i,v⟩
    change eval x ((i,w*v)::scale w r) = _
    rw [eval, eval, ih, Int.cast_mul]
    ring

def value (x : ℕ → ℝ) : Quad → ℝ
  | [] => 0
  | (w,a,b)::r => w*eval x a*eval x b + value x r

@[simp] theorem val_add (x : ℕ → ℝ) (a b : Quad) :
    value x (a ++ b) = value x a + value x b := by
  induction a with
  | nil => simp [value]
  | cons p r ih => rcases p with ⟨w,c,d⟩; simp [value, ih, add_assoc]

private theorem ab_add (k : ℕ) (a b : Lin) :
    atBase k (a ++ b) = atBase k a + atBase k b := by
  induction a with
  | nil => simp [atBase]
  | cons p r ih => cases p; simp [atBase, ih, add_assoc]

private theorem cost_add (a b : Lin) : cost (a ++ b) = cost a + cost b := by
  induction a with
  | nil => simp [cost]
  | cons p r ih => cases p; simp [cost, ih, add_assoc]

def fits (a : Lin) : Bool := a.all fun p => decide (p.1 < 32)

private def spread (i : ℕ) (v : ℤ) (b : Lin) : Lin :=
  b.map fun p => (i + 32*p.1, v*p.2)

private def expand (w : ℤ) (b : Lin) : Lin → Lin
  | [] => []
  | (i,v)::a => spread i (w*v) b ++ expand w b a

private def readAt (x : ℕ → ℝ) (k : ℕ) := x (k%32)*x (k/32)

private theorem spread_eval (x : ℕ → ℝ) (i : ℕ) (v : ℤ) (b : Lin) (hi : i < 32) :
    eval (readAt x) (spread i v b) = (v:ℝ)*x i*eval x b := by
  induction b with
  | nil => simp [spread, eval]
  | cons p r ih =>
    rcases p with ⟨j,u⟩
    change eval _ ((i+32*j,v*u)::spread i v r) = _
    rw [eval, eval, ih, Int.cast_mul]
    simp only [readAt, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ (by decide : 32 > 0), Nat.div_eq_of_lt hi, zero_add]
    ring

private theorem spread_cost (i : ℕ) (v : ℤ) (b : Lin) :
    cost (spread i v b) = v.natAbs * cost b := by
  induction b with
  | nil => simp [spread, cost]
  | cons p r ih =>
    rcases p with ⟨j,u⟩
    change cost ((i+32*j,v*u)::spread i v r) = _
    rw [cost, cost, ih, Int.natAbs_mul, mul_add]

private theorem spread_ab (i : ℕ) (v : ℤ) (b : Lin) :
    atBase 1 (spread i v b) = v * ((radix^i : ℕ) : ℤ) * atBase 32 b := by
  induction b with
  | nil => simp [atBase, spread]
  | cons p r ih =>
    rcases p with ⟨j,u⟩
    change atBase 1 ((i+32*j,v*u)::spread i v r) = _
    rw [atBase, atBase, ih, one_mul, pow_add, Nat.cast_mul]
    ring

private theorem expand_eval (x : ℕ → ℝ) (w : ℤ) (b a : Lin) (ha : fits a) :
    eval (readAt x) (expand w b a) = (w:ℝ)*eval x a*eval x b := by
  induction a with
  | nil => simp [expand, eval]
  | cons p r ih =>
    rcases p with ⟨i,v⟩
    simp [fits] at ha
    rw [expand, eval_add, spread_eval _ _ _ _ ha.1, ih (by simpa [fits] using ha.2),
      eval, Int.cast_mul]
    ring

private theorem expand_ab (w : ℤ) (b a : Lin) :
    atBase 1 (expand w b a) = w * atBase 1 a * atBase 32 b := by
  induction a with
  | nil => simp [expand, atBase]
  | cons p r ih =>
    rcases p with ⟨i,v⟩
    rw [expand, ab_add, spread_ab, ih, atBase, one_mul]
    ring

private theorem expand_cost (w : ℤ) (b a : Lin) :
    cost (expand w b a) = w.natAbs * cost a * cost b := by
  induction a with
  | nil => simp [expand, cost]
  | cons p r ih =>
    rcases p with ⟨i,v⟩
    rw [expand, cost_add, spread_cost, ih, cost, Int.natAbs_mul]
    ring

private def collect : Quad → Lin
  | [] => []
  | (w,a,b)::r => expand w b a ++ expand w a b ++ collect r

def weight : Quad → ℕ
  | [] => 0
  | (w,a,b)::r => 2*w.natAbs*cost a*cost b + weight r

def pack : Quad → ℤ
  | [] => 0
  | (w,a,b)::r => w*(atBase 1 a * atBase 32 b + atBase 1 b * atBase 32 a) + pack r

def legal : Quad → Bool
  | [] => true
  | (_,a,b)::r => fits a && fits b && legal r

private theorem collect_ab (q : Quad) : atBase 1 (collect q) = pack q := by
  induction q with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨w,a,b⟩
    rw [collect, ab_add, ab_add, expand_ab, expand_ab, ih, pack]
    ring

private theorem collect_cost (q : Quad) : cost (collect q) = weight q := by
  induction q with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨w,a,b⟩
    rw [collect, cost_add, cost_add, expand_cost, expand_cost, ih, weight]
    ring

private theorem collect_eval (x : ℕ → ℝ) (q : Quad) (h : legal q) :
    eval (readAt x) (collect q) = 2*value x q := by
  induction q with
  | nil => simp [collect, eval, value]
  | cons p r ih =>
    rcases p with ⟨w,a,b⟩
    simp only [legal, Bool.and_eq_true] at h
    rw [collect, eval_add, eval_add, expand_eval _ _ _ _ h.1.1,
      expand_eval _ _ _ _ h.1.2, ih h.2, value]
    ring

def passes (q : Quad) : Bool := legal q && decide (weight q < radix) && decide (pack q = 0)

theorem passes_sound (q : Quad) (h : passes q) (x : ℕ → ℝ) : value x q = 0 := by
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h
  have hi := uniqueness (collect q) (readAt x) (by rw [collect_cost]; exact h.1.2)
    (by rw [collect_ab]; exact h.2)
  rw [collect_eval x q h.1.1] at hi
  linarith

end Orchard
