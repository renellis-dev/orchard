import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Readable


/-- Entries of the inverse Vandermonde matrix implement coefficient extraction. -/
def node {n : ℕ} (i : Fin n) : ℚ := (i.val : ℚ) + 1

noncomputable def coef {n : ℕ} (k : ℕ) (t : Fin n) : ℚ :=
  if h : k < n then (Matrix.vandermonde (@node n))⁻¹ ⟨k,h⟩ t else 0

lemma lagrange {n k j : ℕ} (hk : k < n) (hj : j < n) :
    ∑ t : Fin n, coef k t * node t ^ j = if k = j then 1 else 0 := by
  have inj : Function.Injective (@node n) := by
    intro i i' e
    simp only [node,add_left_inj] at e
    exact Fin.ext (by exact_mod_cast e)
  have g := nonsing_inv_mul (Matrix.vandermonde (@node n))
    (isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr inj))
  have v := congrFun (congrFun g (⟨k,hk⟩ : Fin n)) (⟨j,hj⟩ : Fin n)
  simpa [coef, hk, Matrix.mul_apply, vandermonde_apply, Matrix.one_apply, Fin.ext_iff] using v

/-- Shift all exponents to natural numbers. -/
def base (q : ℕ) := 3*q^2
def deg (q x v w g : ℕ) := 2*x*v + (base q - (x^2+2*x*w)) + g^2

lemma shift {q x w : ℕ} (hx : x < q) (hw : w < q) : x^2+2*x*w ≤ base q := by
  have h1 := Nat.mul_le_mul (le_of_lt hx) (le_of_lt hx)
  have h2 := Nat.mul_le_mul (le_of_lt hx) (le_of_lt hw)
  unfold base
  nlinarith

lemma degree_top {q x v w g : ℕ} (hx : x < q) (hv : v < q) (hg : g < q) :
    deg q x v w g ≤ 6*q^2 := by
  have h1 := Nat.mul_le_mul (le_of_lt hx) (le_of_lt hv)
  have h2 := Nat.mul_le_mul (le_of_lt hg) (le_of_lt hg)
  unfold deg base
  have h3 : 3*q^2-(x^2+2*x*w) ≤ 3*q^2 := Nat.sub_le _ _
  nlinarith

lemma degree_bottom {q x v w g : ℕ} (hx : x < q) (hw : w < q) (h : x+w = v+g) :
    base q ≤ deg q x v w g ∧ (base q = deg q x v w g ↔ x=g ∧ v=w) := by
  have eq : deg q x v w g + 2*x*g = base q + x^2 + g^2 := by
    unfold deg
    have h1 := Nat.sub_add_cancel (shift hx hw)
    have h2 := congrArg (fun i : ℕ => x*i) h
    dsimp at h2
    nlinarith
  rcases lt_trichotomy x g with hlt|heq|hgt
  · have p1 := Nat.mul_lt_mul_of_pos_right hlt (show 0 < g-x by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at p1
    have a := Nat.mul_le_mul_left x hlt.le
    have b := Nat.mul_le_mul_left g hlt.le
    rw [Nat.mul_comm g x] at b p1
    rw [pow_two,pow_two] at eq
    simp only [show x ≠ g from hlt.ne, false_and, iff_false]
    rw [show 2*x*g = 2*(x*g) by ring] at eq
    omega
  · subst g
    have ev : v=w := by omega
    subst v
    constructor
    · nlinarith
    · simp; nlinarith
  · have p1 := Nat.mul_lt_mul_of_pos_right hgt (show 0 < x-g by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at p1
    have a := Nat.mul_le_mul_left x hgt.le
    have b := Nat.mul_le_mul_left g hgt.le
    rw [Nat.mul_comm g x] at b p1
    rw [pow_two,pow_two] at eq
    simp only [show x ≠ g from hgt.ne', false_and, iff_false]
    rw [show 2*x*g = 2*(x*g) by ring] at eq
    omega

variable {X Y : Type} {q : ℕ}

/-- X is any alphabet indexed by Fin q. -/
abbrev idx (a : X ≃ Fin q) (x : X) := (a x).val

def first (a : X ≃ Fin q) (z : ℚ) (t : Fin (2*q)) (x v : X) : ℚ :=
  node t ^ idx a v * z ^ (2 * idx a x * idx a v)

noncomputable def second (a : X ≃ Fin q) (z : ℚ) (t : Fin (2*q)) (x w : X) : ℚ :=
  coef (idx a x + idx a w) t *
    z ^ (base q - (idx a x ^ 2 + 2 * idx a x * idx a w))

def third (a : X ≃ Fin q) (C : X → Y → ℚ) (z : ℚ) (t : Fin (2*q)) (y : Y) (g : X) : ℚ :=
  node t ^ idx a g * z ^ (idx a g ^ 2) / C g y

def matchIndex (a : X ≃ Fin q) (x v w g : X) : Prop :=
  idx a x + idx a w = idx a v + idx a g

instance (a : X ≃ Fin q) (x v w g : X) : Decidable (matchIndex a x v w g) := by
  unfold matchIndex; infer_instance

def exponent (a : X ≃ Fin q) (x v w g : X) : ℕ :=
  deg q (idx a x) (idx a v) (idx a w) (idx a g)

lemma local_sum (a : X ≃ Fin q) (C : X → Y → ℚ) (z : ℚ) (x v w g : X) (y : Y) :
    (∑ t : Fin (2*q), C x y * first a z t x v * second a z t x w * third a C z t y g) =
    if matchIndex a x v w g then (C x y / C g y) * z ^ exponent a x v w g else 0 := by
  have lim (u b : X) : idx a u + idx a b < 2*q := by
    unfold idx; omega
  calc
    _ = (∑ t : Fin (2*q), coef (idx a x + idx a w) t * node t ^ (idx a v + idx a g)) *
          ((C x y / C g y) * z ^ exponent a x v w g) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      simp only [first,second,third,exponent,deg,pow_add]
      ring
    _ = _ := by
      rw [lagrange (lim x w) (lim v g)]
      unfold matchIndex
      split <;> simp_all

lemma exp_bottom (a : X ≃ Fin q) (x v w g : X) (h : matchIndex a x v w g) :
    base q ≤ exponent a x v w g ∧
    (base q = exponent a x v w g ↔ x=g ∧ v=w) := by
  have inj : Function.Injective (idx a) := fun _ _ e => a.injective (Fin.ext e)
  simpa only [exponent,inj.eq_iff] using degree_bottom (a x).isLt (a w).isLt h

#print axioms local_sum
#print axioms exp_bottom
end Readable
