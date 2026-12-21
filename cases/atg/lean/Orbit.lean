import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open Matrix Finset
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace EdgeSum

abbrev Leg (q p : ℕ) := Matrix (Fin q) (Fin p) ℚ
variable {p q : ℕ}

/-- Sum the two pairings (a,b)(a',b') and (a,b')(a',b) on p symbols.
The four matrices are arbitrary rational local maps to q symbols. -/
def output (A B C D : Leg q p) (i j u v : Fin q) : ℚ :=
  ∑ s, ∑ t, A i s * B j t * (C u s * D v t + C u t * D v s)

def target (i j u v : Fin q) : ℚ :=
  if i=j ∧ u=v then 1 else 0

lemma rank_two (A B C D : Leg q p) (i j : Fin q) :
    (Matrix.of fun u v => output A B C D i j u v).rank ≤ 2 := by
  let L : Matrix (Fin q) (Fin 2) ℚ := Matrix.of fun u k =>
    if k=0 then ∑ s, A i s * C u s else ∑ t, B j t * C u t
  let R : Matrix (Fin 2) (Fin q) ℚ := Matrix.of fun k v =>
    if k=0 then ∑ t, B j t * D v t else ∑ s, A i s * D v s
  have h : (Matrix.of fun u v => output A B C D i j u v) = L * R := by
    ext u v
    simp only [Matrix.mul_apply, Fin.sum_univ_two, L,R, of_apply, if_true,
      show (1 : Fin 2) ≠ 0 by decide, if_false, output]
    conv_rhs => rhs; rw [mul_comm]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  rw [h]
  simpa using (rank_mul_le_left L R).trans (rank_le_card_width L)

lemma full (M : Leg q q) (Z : Matrix (Fin q) (Fin q) ℤ)
    (h : ∀ i j, M i j = (if i=j then 1 else 0) + 2*(Z i j : ℚ)) :
    M.rank = q := by
  let Q := Int.castRingHom ℚ
  let F := Int.castRingHom (ZMod 2)
  let T := 1 + 2 * Z
  have hF : F.mapMatrix T = 1 := by
    have r : (2 : Matrix (Fin q) (Fin q) (ZMod 2)) = 0 := by
      ext i j
      rw [show (2 : Matrix (Fin q) (Fin q) (ZMod 2)) = 1+1 by norm_num]
      by_cases e : i=j <;> simp [Matrix.one_apply,e]
      decide
    unfold T
    rw [map_add,map_mul,map_one,map_ofNat,r,zero_mul,add_zero]
  have hdet : T.det ≠ 0 := by
    intro he
    have e := F.map_det T
    rw [he,map_zero,hF,det_one] at e
    exact zero_ne_one e
  have hQ : Q.mapMatrix T = M := by
    ext i j
    rw [h,RingHom.mapMatrix_apply,Matrix.map_apply]
    simp only [T, two_mul,add_apply,one_apply, Q, Int.coe_castRingHom]
    by_cases e : i=j <;> simp [e]
  have d : M.det ≠ 0 := by
    rw [← hQ,← Q.map_det]
    change (T.det : ℚ) ≠ 0
    exact_mod_cast hdet
  have g := rank_mul_le_left M M⁻¹
  rw [mul_nonsing_inv M (isUnit_iff_ne_zero.mpr d),rank_one] at g
  simpa using le_antisymm (rank_le_card_width M) g

/-- In particular p=q covers the full rational orbit and its singular images. -/
theorem obstruction (hq : 3 ≤ q) (A B C D : Leg q p) :
    ¬ ∃ E : Fin q → Fin q → Fin q → Fin q → ℤ,
        ∀ i j u v, output A B C D i j u v = target i j u v + 2 * (E i j u v : ℚ) := by
  rintro ⟨E,h⟩
  let i : Fin q := ⟨0, by omega⟩
  have r := rank_two A B C D i i
  rw [full _ (Matrix.of (E i i)) (by
    intro u v
    simpa only [of_apply,target,eq_self_iff_true,true_and] using h i i u v)] at r
  omega

def flip : Leg 2 2 := !![0,1;1,0]

theorem sharp : ∀ i j u v : Fin 2, output 1 flip 1 flip i j u v =
    target i j u v + if (i=0 ∧ j=1 ∧ u=0 ∧ v=1) ∨ (i=1 ∧ j=0 ∧ u=1 ∧ v=0)
    then 2 else 0 := by
  simp only [output,Fin.sum_univ_two]
  decide +kernel

#print axioms obstruction
#print axioms sharp
end EdgeSum
