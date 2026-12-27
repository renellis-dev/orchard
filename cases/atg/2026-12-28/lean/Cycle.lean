import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Nonexistence of a one-copy rational restriction at every positive
power in note M, (14). The two alphabets at the leaves have the same
size on input and on output. We first prove a rectangle obstruction
for arbitrary relations containing the matching on the output side.
-/
open Matrix Finset
noncomputable section
namespace Orchard.Cycle

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cell (a b : ι) : Matrix ι ι ℚ :=
  Matrix.of fun i j => if i = a then (if j = b then 1 else 0) else 0

lemma cells : (∑ a : ι, cell a a) = (1 : Matrix ι ι ℚ) := by
  ext i j
  rw [Matrix.sum_apply]
  simp [cell, Matrix.one_apply, eq_comm]

lemma cell_product (A B : Matrix ι ι ℚ) (a b i j : ι) :
    (A * cell a b * B) i j = A i a * B b j := by
  simp [Matrix.mul_apply, cell, mul_ite, ite_mul]

lemma flip_inverse {A B : Matrix ι ι ℚ} (h : A*B = 1) : B*A = 1 := by
  have h0 := congrArg Matrix.toLin' h
  rw [toLin'_mul,toLin'_one] at h0
  apply Matrix.toLin'.injective
  rw [toLin'_mul,toLin'_one]
  exact LinearMap.mul_eq_one_comm.mp
    (show (A.toLin' : Module.End ℚ (ι → ℚ)) * B.toLin' = 1 from h0)

lemma rank_test {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A : Matrix α β ℚ} {B : Matrix β α ℚ} (h : A*B = 1) :
    Fintype.card α ≤ Fintype.card β := by
  have h0 := congrArg Matrix.toLin' h
  rw [toLin'_mul,toLin'_one] at h0
  have hl : Function.LeftInverse A.toLin' B.toLin' :=
    fun x => LinearMap.congr_fun h0 x
  simpa only [Module.finrank_pi] using
    LinearMap.finrank_le_finrank_of_injective hl.injective
/-- Union of supports of the columns specified by a finite set. -/
def rows (B : Matrix ι ι ℚ) (s : Finset ι) : Finset ι :=
  univ.filter fun x => ∃ a ∈ s, B x a ≠ 0

omit [DecidableEq ι] in
lemma row_mem {B : Matrix ι ι ℚ} {s : Finset ι} {i : ι} :
    i ∈ rows B s ↔ ∃ a ∈ s, B i a ≠ 0 := by simp [rows]

lemma many_rows {A B : Matrix ι ι ℚ} (h : A*B = 1) (s : Finset ι) :
    #s ≤ #(rows B s) := by
  let t := rows B s
  let P := A.submatrix (Subtype.val : s → ι) (Subtype.val : t → ι)
  let Q := B.submatrix (Subtype.val : t → ι) (Subtype.val : s → ι)
  have he : P*Q = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ k : t, A i.val k.val * B k.val j.val) = _
    rw [← Finset.sum_subtype t (fun _ => Iff.rfl) (fun k => A i.val k * B k j.val)]
    have hh : ∑ k ∈ t, A i.val k * B k j.val =
        ∑ k, A i.val k * B k j.val := by
      refine Finset.sum_subset (subset_univ _) ?_
      intro k _ hk
      have h0 : B k j.val = 0 := by
        by_contra hne
        exact hk (row_mem.mpr ⟨j.val,j.property,hne⟩)
      rw [h0,mul_zero]
    rw [hh,← Matrix.mul_apply,h]
    simp [Matrix.one_apply,Subtype.ext_iff]
  simpa only [Fintype.card_coe,t] using rank_test he

/-- A restriction between the two table tensors is exactly this
system of slice equations. The right matrix is already transposed.
Each T is the coefficient table of one row of the center map. -/
def Cover (E F : ι → ι → Prop) : Prop :=
  ∃ A B : Matrix ι ι ℚ, ∀ a b, F a b → ∃ T : Matrix ι ι ℚ,
    (∀ x y, T x y ≠ 0 → E x y) ∧ A*T*B = cell a b

theorem rectangle {E F : ι → ι → Prop} (h : Cover E F)
    (diag : ∀ a, F a a) (s t : Finset ι)
    (hst : ∀ i ∈ s, ∀ j ∈ t, F i j) :
    ∃ u v : Finset ι, #s ≤ #u ∧ #t ≤ #v ∧ ∀ x ∈ u, ∀ y ∈ v, E x y := by
  obtain ⟨A,B,h⟩ := h
  choose V _ hv using (fun i => h i i (diag i))
  let Z := ∑ i, V i
  have hZ : A*Z*B = 1 := by
    unfold Z
    rw [Matrix.mul_sum,Matrix.sum_mul]
    simp_rw [hv]
    exact cells
  let P := Z*B
  let Q := A*Z
  have hP : A*P = 1 := by unfold P; rw [← Matrix.mul_assoc,hZ]
  have hQ : Q*B = 1 := hZ
  have hB : Bᵀ*Qᵀ = 1 := by rw [← transpose_mul,hQ,transpose_one]
  refine ⟨rows P s,rows Qᵀ t,many_rows hP s,many_rows hB t,?_⟩
  intro x hx y hy
  obtain ⟨a,ha,hx⟩ := row_mem.mp hx
  obtain ⟨b,hb,hy⟩ := row_mem.mp hy
  obtain ⟨T,hs,he⟩ := h a b (hst a ha b hb)
  have hi : P*cell a b*Q = T := by
    rw [← he, ← Matrix.mul_assoc P (A*T) B, ← Matrix.mul_assoc P A T, flip_inverse hP,
        Matrix.one_mul, Matrix.mul_assoc T B Q, flip_inverse hQ, Matrix.mul_one]
  apply hs
  rw [← hi,cell_product]
  exact mul_ne_zero hx hy
def Edge (x y : Fin 4) : Prop := y = x ∨ y = x+1
def Block (x y : Fin 4) : Prop := x.val/2 = y.val/2

def Product (n : ℕ) (E : Fin 4 → Fin 4 → Prop)
    (x y : Fin n → Fin 4) : Prop := ∀ i, E (x i) (y i)

lemma edge_same : ∀ x y b : Fin 4, Edge x b → Edge y b →
    decide (x = b) = decide (y = b) → x = y := by
  unfold Edge
  decide

lemma edge_joint : ∀ x y b d : Fin 4,
    Edge x b → Edge y b → Edge x d → Edge y d →
    decide (x = b) = true → decide (y = b) = false → b = d := by
  unfold Edge
  decide

/-- A rectangle with at least 2^n rows has at most one column. -/
lemma one_column {n : ℕ} {s t : Finset (Fin n → Fin 4)}
    (hs : 2^n ≤ #s) (h : ∀ x ∈ s, ∀ y ∈ t, Product n Edge x y) :
    #t ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro b hb d hd
  let code : s → Fin n → Bool := fun x i => decide (x.val i = b i)
  have hi : Function.Injective code := by
    intro x y hxy
    apply Subtype.ext
    funext i
    exact edge_same _ _ _ (h x x.property b hb i) (h y y.property b hb i)
      (congrFun hxy i)
  have he : Fintype.card s = Fintype.card (Fin n → Bool) := by
    refine le_antisymm (Fintype.card_le_of_injective _ hi) ?_
    simpa using hs
  have sur := ((Fintype.bijective_iff_injective_and_card code).mpr ⟨hi,he⟩).2
  obtain ⟨x,hx⟩ := sur (fun _ => true)
  obtain ⟨y,hy⟩ := sur (fun _ => false)
  funext i
  exact edge_joint _ _ _ _ (h x x.property b hb i) (h y y.property b hb i)
    (h x x.property d hd i) (h y y.property d hd i) (congrFun hx i) (congrFun hy i)

def embed (x : Bool) : Fin 4 := if x then 1 else 0

lemma inside_block : ∀ x y, Block (embed x) (embed y) := by
  unfold Block
  decide

theorem cycle_never_one (n : ℕ) (hn : 0 < n) :
    ¬ Cover (Product n Edge) (Product n Block) := by
  intro h
  let f : (Fin n → Bool) → Fin n → Fin 4 := fun x i => embed (x i)
  let s := univ.image f
  have hi : Function.Injective f := by
    intro x y hxy
    funext i
    have hin : ∀ a b, embed a = embed b → a = b := by decide
    exact hin _ _ (congrFun hxy i)
  have hc : #s = 2^n := by
    unfold s
    rw [card_image_of_injective _ hi]
    simp
  have hb : ∀ x ∈ s, ∀ y ∈ s, Product n Block x y := by
    intro x hx y hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    exact fun i => inside_block (a i) (b i)
  obtain ⟨u,v,hu,hv,he⟩ := rectangle h (fun _ _ => rfl) s s hb
  rw [hc] at hu hv
  have le := hv.trans (one_column hu he)
  exact (not_le.mpr (one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn.ne')) le

end Orchard.Cycle
