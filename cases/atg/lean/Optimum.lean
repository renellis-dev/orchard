import Exclude45
import Exclude36

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ExactExtraction
variable {m n : ℕ}


/-! The displayed coefficient equations use the same index order as the note.
For example, the assertion 'FourMaps S 4 5' quantifies over all rational
4×8, 4×8, 5×8 and 5×8 matrices. -/

def FourMaps (S : Matrix Word Word ℚ) (m n : ℕ) : Prop :=
  ∃ (A B : Leg m) (C D : Leg n),
    ∀ i i' : Fin m, ∀ j j' : Fin n,
      (∑ y, (∑ x, A i x * B i' x * S x y) * (C j y * D j' y)) =
        (if i = i' then 1 else 0) * (if j = j' then 1 else 0)

lemma original_coordinates (S : Matrix Word Word ℚ) :
    FourMaps S m n ↔ Extract S m n := by
  constructor
  · rintro ⟨A,B,C,D,e⟩
    refine ⟨A,B,C,D,?_⟩
    ext ⟨i,i'⟩ ⟨j,j'⟩
    simpa only [Matrix.mul_apply, transpose_apply, liftPair, of_apply,
      target,vecMulVec_apply,eye,Matrix.one_apply] using e i i' j j'
  · rintro ⟨A,B,C,D,e⟩
    refine ⟨A,B,C,D,fun i i' j j' => ?_⟩
    simpa only [Matrix.mul_apply, transpose_apply, liftPair, of_apply,
      target,vecMulVec_apply,eye,Matrix.one_apply] using
      congrFun (congrFun e (i,i')) (j,j')

/-- One input has the coefficient -1 precisely at the pair of bits (0,0). -/
def coefficient (x y : Word) (b : ℕ) : ℚ :=
  if x.val.testBit b = false ∧ y.val.testBit b = false then -1 else 1

def threeCopies : Matrix Word Word ℚ :=
  Matrix.of fun x y => coefficient x y 0 * coefficient x y 1 * coefficient x y 2

def reverseBits : Word ≃ Word where
  toFun i := ⟨7-i.val, by omega⟩
  invFun i := ⟨7-i.val, by omega⟩
  left_inv i := by ext; simp; omega
  right_inv i := by ext; simp; omega

lemma input_signs : ∀ x y, threeCopies (reverseBits x) (reverseBits y) = W x y := by
  decide +kernel

lemma walsh_signs : ∀ x y, W (reverseBits x) (reverseBits y) = threeCopies x y := by
  decide +kernel

lemma relabel {S T : Matrix Word Word ℚ} (e : Word ≃ Word)
    (eq : ∀ x y, S (e x) (e y) = T x y) (h : Extract S m n) :
    Extract T m n := by
  rw [← original_coordinates] at h ⊢
  obtain ⟨A,B,C,D,z⟩ := h
  refine ⟨A.submatrix id e,B.submatrix id e,C.submatrix id e,D.submatrix id e,?_⟩
  intro i i' j j'
  rw [← z i i' j j']
  conv_rhs => rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro y _
  simp only [submatrix_apply, id_eq]
  congr 1
  rw [← e.sum_comp (fun x => A i x * B i' x * S x (e y))]
  simp only [eq]

theorem equivalence : FourMaps threeCopies m n ↔ Extract W m n := by
  rw [original_coordinates]
  exact ⟨relabel reverseBits input_signs, relabel reverseBits walsh_signs⟩

def rowId : Word → Fin 4 := ![0,2,3,2,3,1,3,2]
def colId : Word → Fin 4 := ![0,2,2,2,3,3,3,1]
def rowWt : Word → ℚ := ![1,-1,-1,1,1,1,1,1]
def colWt : Word → ℚ := ![1,-1,1,1,-1,1,1,1]
def groupMap (f : Word → Fin 4) (p : Word → ℚ) : Leg 4 :=
  Matrix.of fun i x => if f x = i then p x else 0

lemma groupEq (f : Word → Fin 4) (p : Word → ℚ) (i j : Fin 4) (x : Word) :
    groupMap f 1 i x * groupMap f p j x =
      (if i = j then 1 else 0) * groupMap f p i x := by
  simp only [groupMap, of_apply, Pi.one_apply]
  by_cases hi : f x = i <;> by_cases he : i = j
  · simp [hi,he]
  · simp [hi,he]
  · simp [hi]
  · simp [hi,he]

lemma table_eq : ∀ (i j : Fin 4),
    (∑ y, (∑ x, groupMap rowId rowWt i x * W x y) * groupMap colId colWt j y) = 1 := by
  decide +kernel

theorem attainable : FourMaps threeCopies 4 4 := by
  rw [equivalence, ← original_coordinates]
  refine ⟨groupMap rowId 1,groupMap rowId rowWt,groupMap colId 1,groupMap colId colWt,?_⟩
  intro i i' j j'
  conv_rhs =>
    rw [← mul_one ((if i = i' then (1:ℚ) else 0) * (if j = j' then 1 else 0))]
    rhs
    rw [← table_eq i j]
  simp only [groupEq, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem question_after_C6 : ¬ FourMaps threeCopies 4 5 := fun h =>
  exclude45 (equivalence.mp h)

theorem upper_bound {m n : ℕ} (h : FourMaps threeCopies m n) : m*n ≤ 16 := by
  by_cases hm : m = 0
  · simp [hm]
  by_cases hn : n = 0
  · simp [hn]
  letI : NeZero m := ⟨hm⟩
  letI : NeZero n := ⟨hn⟩
  have e := equivalence.mp h
  have hmn := bound unitW e
  have bad : (m,n) = (4,5) ∨ (m,n) = (5,4) ∨ (m,n) = (3,6) ∨ (m,n) = (6,3) ∨ m*n ≤ 16 := by
    have hsmall : ∀ a b : Fin 9, a.val + b.val ≤ 9 →
        (a.val,b.val) = (4,5) ∨ (a.val,b.val) = (5,4) ∨ (a.val,b.val) = (3,6) ∨
        (a.val,b.val) = (6,3) ∨ a.val*b.val ≤ 16 := by decide +kernel
    exact hsmall ⟨m,by omega⟩ ⟨n,by omega⟩ hmn
  simp only [Prod.mk.injEq] at bad
  rcases bad with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|good
  · exact (exclude45 e).elim
  · exact (exclude45 (swap symW e)).elim
  · exact (exclude36 e).elim
  · exact (exclude36 (swap symW e)).elim
  · exact good

theorem three_copy_optimum :
    FourMaps threeCopies 4 4 ∧ (∀ m n : ℕ, FourMaps threeCopies m n → m*n ≤ 16) :=
  ⟨attainable, fun _ _ => upper_bound⟩

#print axioms question_after_C6
#print axioms attainable
#print axioms three_copy_optimum
end ExactExtraction
