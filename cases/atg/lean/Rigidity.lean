import Mathlib.Data.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Exact restrictions of the three-bit Walsh tensor over the rationals. -/
open Matrix Module Set
open scoped BigOperators Matrix
set_option autoImplicit false

namespace ExactExtraction


abbrev Word := Fin 8
abbrev Leg (m : ℕ) := Matrix (Fin m) Word ℚ
abbrev Pair (m : ℕ) := Fin m × Fin m

variable {m n : ℕ}

/-- The two local maps on one side give a rank-one matrix for each input word. -/
def liftPair (A B : Leg m) : Matrix (Pair m) Word ℚ :=
  Matrix.of fun p x => A p.1 x * B p.2 x

def eye (m : ℕ) : Pair m → ℚ := fun p => (1 : Matrix (Fin m) (Fin m) ℚ) p.1 p.2

def target (m n : ℕ) : Matrix (Pair m) (Pair n) ℚ := vecMulVec (eye m) (eye n)

/-- All four site maps are arbitrary rational matrices. -/
def Extract (H : Matrix Word Word ℚ) (m n : ℕ) : Prop :=
  ∃ (A B : Leg m) (C D : Leg n), liftPair A B * H * (liftPair C D)ᵀ = target m n

def Sparse (P : Leg m) : Prop :=
  ∀ (x : Word) (i j : Fin m), i ≠ j → P i x * P j x = 0

def Blocks (H : Matrix Word Word ℚ) (m n : ℕ) : Prop :=
  ∃ (P : Leg m) (Q : Leg n), Sparse P ∧ Sparse Q ∧
    ∀ i j, (P * H * Qᵀ) i j = 1

lemma le_rank_embed {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (U : Matrix α β ℚ) (V : Matrix α γ ℚ) (f : β → γ)
    (h : ∀ i, V.col (f i) = U.col i) : U.rank ≤ V.rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  exact ⟨f i, h i⟩

/-- Sylvester's estimate by adding a ninth column and a ninth row. -/
lemma sides_bound {H : Matrix Word Word ℚ} (hH : IsUnit H)
    (U : Matrix (Pair m) Word ℚ) (V : Matrix (Pair n) Word ℚ)
    (he : U * H * Vᵀ = target m n) : U.rank + V.rank ≤ 9 := by
  let L : Matrix (Pair m) (Word ⊕ Unit) ℚ :=
    Matrix.of fun i j => Sum.elim (fun x => (U * H) i x) (fun _ => -eye m i) j
  let R : Matrix (Pair n) (Word ⊕ Unit) ℚ :=
    Matrix.of fun i j => Sum.elim (fun y => V i y) (fun _ => eye n i) j
  have hz : L * Rᵀ = 0 := by
    ext i j
    have g := congrFun (congrFun he i) j
    rw [Matrix.mul_apply] at g
    simp only [target, vecMulVec_apply, transpose_apply] at g
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    simp [L, R, g]
  have a : (U * H).rank ≤ L.rank := le_rank_embed _ _ Sum.inl (fun _ => rfl)
  have b : V.rank ≤ R.rank := le_rank_embed _ _ Sum.inl (fun _ => rfl)
  rw [rank_mul_eq_left_of_isUnit_det H U ((Matrix.isUnit_iff_isUnit_det H).mp hH)] at a
  have c := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  rw [Matrix.rank_transpose] at c
  simp [Word] at c
  omega

lemma eye_range [NeZero n] (U : Matrix (Pair m) Word ℚ) (V : Matrix (Pair n) Word ℚ)
    {H : Matrix Word Word ℚ} (he : U * H * Vᵀ = target m n) :
    eye m ∈ Submodule.span ℚ (Set.range U.col) := by
  rw [← Matrix.range_mulVecLin]
  refine ⟨(H * Vᵀ).col (0,0), ?_⟩
  funext i
  change (U * (H * Vᵀ)) i (0,0) = _
  rw [← Matrix.mul_assoc, he]
  change eye m i * (1 : Matrix (Fin n) (Fin n) ℚ) 0 0 = _
  simp

lemma colBasis (U : Matrix (Pair m) Word ℚ) :
    ∃ t : Fin U.rank → Word,
    ∀ z ∈ Submodule.span ℚ (Set.range U.col),
      ∃ d : Fin U.rank → ℚ, ∀ p, ∑ k, U p (t k) * d k = z p := by
  classical
  obtain ⟨κ, a, hinj, he, hli⟩ := exists_linearIndependent' ℚ U.col
  letI : Fintype κ := Fintype.ofInjective a hinj
  have hc : Fintype.card κ = U.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← he, finrank_span_eq_card hli]
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨a ∘ e, ?_⟩
  intro z hz
  let W : Matrix (Pair m) κ ℚ := Matrix.of fun p k => U p (a k)
  rw [← he] at hz
  change z ∈ Submodule.span ℚ (Set.range W.col) at hz
  rw [← Matrix.range_mulVecLin] at hz
  obtain ⟨u, hu⟩ := hz
  refine ⟨u ∘ e, fun p => ?_⟩
  exact (e.sum_comp (fun k => U p (a k) * u k)).trans (congrFun hu p)

/-- A compressed identity decomposition. -/
lemma factorId {r : ℕ} (A B : Leg m) (t : Fin r → Word) (d : Fin r → ℚ)
    (h : ∀ p, ∑ k, liftPair A B p (t k) * d k = eye m p) :
    ∃ (X : Matrix (Fin m) (Fin r) ℚ) (Y : Matrix (Fin r) (Fin m) ℚ),
      X * Y = 1 ∧ (∀ i k, X i k = A i (t k)) ∧ ∀ i k, Y i k = B k (t i) * d i := by
  let X : Matrix (Fin m) (Fin r) ℚ := Matrix.of fun i k => A i (t k)
  let Y : Matrix (Fin r) (Fin m) ℚ := Matrix.of fun k j => B j (t k) * d k
  refine ⟨X,Y,?_,fun i k => rfl,fun i k => rfl⟩
  ext i j
  simpa only [Matrix.mul_apply, X, Y, of_apply, liftPair, eye, mul_assoc] using h (i,j)

lemma side_lower (A B : Leg m) (he : eye m ∈ Submodule.span ℚ (Set.range (liftPair A B).col)) :
    m ≤ (liftPair A B).rank := by
  obtain ⟨t,ht⟩ := colBasis (liftPair A B)
  obtain ⟨d,hd⟩ := ht _ he
  obtain ⟨X,Y,hXY,_⟩ := factorId A B t d hd
  have h := (rank_mul_le_left X Y).trans (rank_le_card_width X)
  simpa [hXY] using h

/-- A rank-one matrix lying in the diagonal span has at most one nonzero entry.
The change of basis here uses the left factors of the selected columns. -/
lemma side_sparse (A B : Leg m) (he : eye m ∈ Submodule.span ℚ (Set.range (liftPair A B).col))
    (hr : (liftPair A B).rank = m) :
    ∃ L : Matrix (Fin m) (Pair m) ℚ, L *ᵥ eye m = 1 ∧ Sparse (L * liftPair A B) := by
  have hb := colBasis (liftPair A B)
  rw [hr] at hb
  obtain ⟨t,ht⟩ := hb
  obtain ⟨d,hd⟩ := ht _ he
  obtain ⟨X,Y,hXY,hX,hY⟩ := factorId A B t d hd
  have hYX : Y * X = 1 := Matrix.mul_eq_one_comm.mp hXY
  let E (i j : Fin m) (p : Pair m) : ℚ := Y i p.1 * X p.2 j
  let L : Matrix (Fin m) (Pair m) ℚ := Matrix.of fun i => E i i
  have control (i j : Fin m) (x : Word) :
      (∑ p, E i j p * liftPair A B p x) = (Y * A) i x * (Bᵀ * X) x j := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, E, liftPair, of_apply,
      transpose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have zero (i j : Fin m) (ij : i ≠ j) (x : Word) :
      (Y * A) i x * (Bᵀ * X) x j = 0 := by
    have mem : (liftPair A B).col x ∈ Submodule.span ℚ (Set.range (liftPair A B).col) :=
      Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨e,he'⟩ := ht _ mem
    have repr (l k : Fin m) :
        (Y * A) l x * (Bᵀ * X) x k =
        ∑ u, ((Y * A) l (t u) * (Bᵀ * X) (t u) k) * e u := by
      rw [← control]
      simp_rw [← control, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      apply Finset.sum_congr rfl
      intro p _
      simp_rw [mul_assoc]
      rw [← Finset.mul_sum, he']
      rfl
    have yt (l u : Fin m) : (Y * A) l (t u) = if l = u then 1 else 0 := by
      have g := congrFun (congrFun hYX l) u
      simpa [Matrix.mul_apply, hX, Matrix.one_apply] using g
    have other : (Y * A) i x * (Bᵀ * X) x j =
        (∑ u, (Y * A) i (t u) * (Bᵀ * X) (t u) j * e u) := repr i j
    simp [yt] at other
    have basisOff (i j : Fin m) (hij : i ≠ j) : (Bᵀ * X) (t i) j = 0 := by
      -- Derive the weighted row, and cancel its nonzero coefficient.
      have eq (l : Fin m) : (Bᵀ * X) (t i) l * d i =
          (1 : Matrix (Fin m) (Fin m) ℚ) i l := by
        calc
          _ = (Y * X) i l := by
            simp only [Matrix.mul_apply, transpose_apply, Finset.sum_mul, hY]
            apply Finset.sum_congr rfl
            intro k _
            ring
          _ = _ := by rw [hYX]
      have hn := eq i
      rw [Matrix.one_apply_eq] at hn
      have dn : d i ≠ 0 := by intro h; simp [h] at hn
      have eij := eq j
      rw [Matrix.one_apply, if_neg hij] at eij
      exact (mul_eq_zero.mp eij).resolve_right dn
    simpa [basisOff i j ij] using other
  refine ⟨L,?_,?_⟩
  · funext i
    change (∑ p, E i i p * eye m p) = 1
    have g := congrFun (congrFun hYX i) i
    simpa [E, eye, Fintype.sum_prod_type, Matrix.one_apply, Matrix.mul_apply] using g
  · intro x i j ij
    have val (l : Fin m) : (L * liftPair A B) l x =
        (Y * A) l x * (Bᵀ * X) x l := control l l x
    rw [val, val]
    calc
      _ = ((Y * A) i x * (Bᵀ * X) x j) * ((Y * A) j x * (Bᵀ * X) x i) := by ring
      _ = 0 := by rw [zero i j ij x, zero_mul]

lemma transpose_target (m n : ℕ) : (target m n)ᵀ = target n m := by
  ext i j
  simp [target, vecMulVec_apply, mul_comm]

lemma flip_equation {U : Matrix (Pair m) Word ℚ} {V : Matrix (Pair n) Word ℚ}
    {H : Matrix Word Word ℚ} (he : U * H * Vᵀ = target m n) :
    V * Hᵀ * Uᵀ = target n m := by
  have ht := congrArg Matrix.transpose he
  rwa [transpose_mul, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, transpose_target] at ht

lemma swap {H : Matrix Word Word ℚ} (hH : Hᵀ = H)
    (h : Extract H m n) : Extract H n m := by
  obtain ⟨A,B,C,D,e⟩ := h
  exact ⟨C,D,A,B,hH ▸ flip_equation e⟩

theorem bound [NeZero m] [NeZero n] {H : Matrix Word Word ℚ} (hH : IsUnit H)
    (h : Extract H m n) : m + n ≤ 9 := by
  obtain ⟨A,B,C,D,e⟩ := h
  have a := side_lower A B (eye_range _ _ e)
  have b := side_lower C D (eye_range _ _ (flip_equation e))
  have d := sides_bound hH _ _ e
  omega

lemma diag_target (L : Matrix (Fin m) (Pair m) ℚ) (R : Matrix (Fin n) (Pair n) ℚ)
    (hl : L *ᵥ eye m = 1) (hr : R *ᵥ eye n = 1) (i : Fin m) (j : Fin n) :
    (L * target m n * Rᵀ) i j = 1 := by
  have h : (L * target m n * Rᵀ) i j = (L *ᵥ eye m) i * (R *ᵥ eye n) j := by
    simp only [Matrix.mul_apply, target, vecMulVec_apply, transpose_apply, mulVec,
      dotProduct, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro u _
    ring
  simp [h,hl,hr]

/-- The reduction is valid for arbitrary rational linear maps at every site.
No support restriction on the four input maps is assumed. -/
theorem rigidity [NeZero m] [NeZero n] {H : Matrix Word Word ℚ} (hH : IsUnit H)
    (heq : m + n = 9) (h : Extract H m n) : Blocks H m n := by
  obtain ⟨A,B,C,D,e⟩ := h
  have ea := eye_range _ _ e
  have eb := eye_range _ _ (flip_equation e)
  have a := side_lower A B ea
  have b := side_lower C D eb
  have d := sides_bound hH _ _ e
  obtain ⟨L,hl,sl⟩ := side_sparse A B ea (by omega)
  obtain ⟨R,hr,sr⟩ := side_sparse C D eb (by omega)
  refine ⟨_,_,sl,sr,?_⟩
  intro i j
  rw [transpose_mul, Matrix.mul_assoc L, ← Matrix.mul_assoc,
      Matrix.mul_assoc L, e]
  exact diag_target _ _ hl hr i j

#print axioms bound
#print axioms rigidity

end ExactExtraction
