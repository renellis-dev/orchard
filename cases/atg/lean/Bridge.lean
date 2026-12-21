import Optimum
import Limit
import Unassisted

open ExactExtraction Filter Topology Finset
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2600000

namespace Readable

/-- The finite and asymptotic questions in the very same coordinate convention. -/
def binaryIndex (x : Word) (i : Fin 3) : Bit :=
  if x.val.testBit i.val then 1 else 0

lemma binary_inj : Function.Injective binaryIndex := by
  have h : ∀ x y : Word, (∀ i : Fin 3, binaryIndex x i = binaryIndex y i) → x=y := by
    decide +kernel
  exact fun x y e => h x y (congrFun e)

noncomputable def binaryEquiv : Word ≃ Bits 3 :=
  Equiv.ofBijective binaryIndex (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨binary_inj, by simp [Bits,Words,Bit,Word,Fintype.card_fun]⟩)

lemma signed_tensor (x y : Word) :
    copies 3 (eto (-1)) (binaryEquiv x) (binaryEquiv y) = threeCopies x y := by
  change copies 3 (eto (-1)) (binaryIndex x) (binaryIndex y) = threeCopies x y
  unfold copies
  rw [Fin.prod_univ_three]
  have bit (i : Fin 3) :
      eto (-1) (binaryIndex x i) (binaryIndex y i) = coefficient x y i.val := by
    rcases Bool.eq_false_or_eq_true (x.val.testBit i.val) with e1|e1 <;>
      rcases Bool.eq_false_or_eq_true (y.val.testBit i.val) with e2|e2 <;>
      simp [eto,binaryIndex,coefficient,e1,e2]
  simp only [bit]
  rfl

variable {M N : ℕ}

lemma transform (A B : Bits 3 → Fin M → ℚ) (C D : Bits 3 → Fin N → ℚ)
    (v w : Fin M) (u t : Fin N) :
    (∑ y, ∑ _e : Fin 1, ∑ x, copies 3 (eto (-1)) x y * A x v * B x w * C y u * D y t) =
    ∑ j : Word, (∑ i : Word, A (binaryEquiv i) v * B (binaryEquiv i) w * threeCopies i j) *
       (C (binaryEquiv j) u * D (binaryEquiv j) t) := by
  rw [← binaryEquiv.sum_comp]
  apply sum_congr rfl
  intro j _
  rw [Fintype.sum_unique, ← binaryEquiv.sum_comp, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [signed_tensor]
  ring

theorem bridge :
    Admits (copies 3 (eto (-1))) 1 M N ↔ FourMaps threeCopies M N := by
  constructor
  · rintro ⟨A,B,C,D,h⟩
    refine ⟨Matrix.of fun v i => A 0 (binaryEquiv i) v,
      Matrix.of fun w i => B 0 (binaryEquiv i) w,
      Matrix.of fun u j => C 0 (binaryEquiv j) u,
      Matrix.of fun t j => D 0 (binaryEquiv j) t,?_⟩
    intro v w u t
    have hh := h v w u t
    simp only [Fintype.sum_unique,Fin.default_eq_zero] at hh
    have e := transform (A 0) (B 0) (C 0) (D 0) v w u t
    simp only [Fintype.sum_unique] at e
    simp only [Matrix.of_apply, ← e, hh]
    by_cases eq1 : v=w <;> by_cases eq2 : u=t <;> simp [eq1,eq2]
  · rintro ⟨A,B,C,D,h⟩
    refine ⟨fun _ x v => A v (binaryEquiv.symm x),
      fun _ x w => B w (binaryEquiv.symm x),
      fun _ y u => C u (binaryEquiv.symm y),
      fun _ y t => D t (binaryEquiv.symm y),?_⟩
    intro v w u t
    have e := transform (fun x i => A i (binaryEquiv.symm x))
      (fun x i => B i (binaryEquiv.symm x)) (fun x j => C j (binaryEquiv.symm x))
      (fun x j => D j (binaryEquiv.symm x)) v w u t
    simp only [Equiv.symm_apply_apply,h] at e
    rw [e]
    by_cases eq1 : v=w <;> by_cases eq2 : u=t <;> simp [eq1,eq2]

theorem signed_three :
    Admits (copies 3 (eto (-1))) 1 4 4 ∧
      (∀ m n : ℕ, Admits (copies 3 (eto (-1))) 1 m n → m*n ≤ 16) :=
  ⟨bridge.mpr attainable, fun _ _ h => upper_bound (bridge.mp h)⟩

#print axioms signed_three
end Readable
