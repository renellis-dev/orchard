import Rigidity

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ExactExtraction
variable {m n : ℕ}


/-- Walsh signs after complementing all input bits. -/
def parity (x y : Word) : Bool :=
  let z := x.val &&& y.val
  (z.testBit 0 ^^ z.testBit 1) ^^ z.testBit 2

def W : Matrix Word Word ℚ :=
  Matrix.of fun x y => if parity x y then -1 else 1

lemma signW (x y : Word) : W x y = 1 ∨ W x y = -1 := by
  simp only [W, of_apply]
  split <;> simp

lemma sqW (x y : Word) : W x y * W x y = 1 := by
  rcases signW x y with h|h <;> simp [h]

lemma symW : Wᵀ = W := by
  ext x y
  simp only [transpose_apply, W, of_apply, parity, Nat.and_comm y.val x.val]

def nz (v : Word → ℚ) := Finset.univ.filter fun x => v x ≠ 0

lemma walsh_half : ∀ (a b : Word), a ≠ b →
    (nz fun x => W x a + W x b).card = 4 ∧ (nz fun x => W x a - W x b).card = 4 := by
  decide +kernel

lemma walsh_inner : ∀ (a b : Word), (∑ x, W x a * W x b) = if a=b then (8:ℚ) else 0 := by
  decide +kernel

lemma unitW : IsUnit W := by
  have g : W * ((1/8:ℚ) • W) = 1 := by
    conv_lhs => lhs; rw [← symW]
    rw [Matrix.mul_smul]
    ext i j
    simp only [smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply,
      walsh_inner, Matrix.one_apply]
    split <;> norm_num
  exact Matrix.isUnit_of_right_inverse g

@[simp] lemma mem_nz {x : Word} {v : Word → ℚ} : x ∈ nz v ↔ v x ≠ 0 := by
  simp [nz]

def supp (P : Leg m) (i : Fin m) := nz (P i)
def hit (P : Leg m) (v : Word → ℚ) (i : Fin m) := supp P i ∩ nz v
def singles (P : Leg m) := univ.filter fun i => (supp P i).card = 1
def readMass (P : Leg m) (v : Word → ℚ) (i : Fin m) := ∑ x, P i x * v x
def constantCol (P : Leg m) (a : Word) := ∃ s : ℚ, s ≠ 0 ∧ ∀ i, (P * W) i a = s
def full (P : Leg m) := ∀ i, 1 ≤ (supp P i).card
def links (P : Leg m) (Q : Leg n) := ∀ i j, (P * W * Qᵀ) i j = 1

@[simp] lemma mem_supp {P : Leg m} {i : Fin m} {x : Word} :
    x ∈ supp P i ↔ P i x ≠ 0 := mem_nz

@[simp] lemma mem_hit {P : Leg m} {i : Fin m} {x : Word} {v : Word → ℚ} :
    x ∈ hit P v i ↔ P i x ≠ 0 ∧ v x ≠ 0 := by simp [hit]

lemma mass_hit (P : Leg m) (v : Word → ℚ) (i : Fin m) :
    readMass P v i = ∑ x ∈ hit P v i, P i x * v x := by
  symm
  apply Finset.sum_subset (subset_univ _)
  intro x _ hx
  by_cases h : P i x = 0
  · simp [h]
  · have hz : v x = 0 := by simpa [h] using hx
    simp [hz]

lemma uniqueAt {P : Leg m} (hp : Sparse P) (x : Word) {i j : Fin m}
    (hi : P i x ≠ 0) (hj : P j x ≠ 0) : i = j := by
  by_contra h
  exact mul_ne_zero hi hj (hp x i j h)

lemma counts {P : Leg m} (hp : Sparse P) (f : Fin m → Finset Word)
    (hf : ∀ i, f i ⊆ supp P i) :
    (∑ i, (f i).card) = (univ.biUnion f).card := by
  symm
  apply card_biUnion
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro x xi xj
  exact hij (uniqueAt hp x (mem_supp.mp (hf i xi)) (mem_supp.mp (hf j xj)))

lemma total {P : Leg m} (hp : Sparse P) : (∑ i, (supp P i).card) ≤ 8 := by
  rw [counts hp _ (fun _ => Finset.Subset.refl _)]
  simpa [Word] using card_le_univ (univ.biUnion (supp P))

lemma hitbounds {P : Leg m} (hp : Sparse P) {v : Word → ℚ}
    (hn : ∀ i, readMass P v i ≠ 0) :
    m ≤ (nz v).card ∧ ((nz v).card = m →
      (∀ i, (hit P v i).card = 1) ∧ ∀ x, v x ≠ 0 → ∃ i, P i x ≠ 0) := by
  have h : ∀ i, 1 ≤ (hit P v i).card := by
    intro i
    by_contra! he
    have he' : hit P v i = ∅ := card_eq_zero.mp (by omega)
    apply hn i
    rw [mass_hit, he', sum_empty]
  have ss : (univ.biUnion (hit P v)) ⊆ nz v := by
    intro x hx
    obtain ⟨i,_,g⟩ := mem_biUnion.mp hx
    exact (mem_inter.mp g).2
  have h1 : (∑ _i : Fin m, 1) ≤ ∑ i, (hit P v i).card :=
    sum_le_sum (fun i _ => h i)
  have h2 := counts hp (hit P v) (fun _ => inter_subset_left)
  have h3 := card_le_card ss
  have h4 : (∑ _i : Fin m, 1 : ℕ) = m := by simp
  constructor
  · omega
  intro e
  constructor
  · have eq := (sum_eq_sum_iff_of_le (s := univ)
        (f := fun _ : Fin m => (1 : ℕ)) (g := fun i => (hit P v i).card)
        (fun i _ => h i)).mp (by omega)
    exact fun i => (eq i (mem_univ i)).symm
  · intro x hv
    have h5 : x ∈ univ.biUnion (hit P v) := by
      rw [eq_of_subset_of_card_le ss (by omega)]
      exact mem_nz.mpr hv
    obtain ⟨i,_,g⟩ := mem_biUnion.mp h5
    exact ⟨i,(mem_hit.mp g).1⟩

lemma links_flip {P : Leg m} {Q : Leg n} (h : links P Q) : links Q P := by
  intro j i
  have a : Q * W * Pᵀ = (P * W * Qᵀ)ᵀ := by
    rw [transpose_mul, transpose_mul, symW, transpose_transpose, Matrix.mul_assoc]
  rw [a, transpose_apply]
  exact h i j

lemma full_right [NeZero m] {P : Leg m} {Q : Leg n} (h : links P Q) : full Q := by
  intro j
  by_contra! hn
  have he : supp Q j = ∅ := card_eq_zero.mp (by omega)
  have hz (x : Word) : Q j x = 0 := by
    by_contra hc
    have a := mem_supp.mpr hc
    simp [he] at a
  have k := h 0 j
  rw [Matrix.mul_apply] at k
  simp [hz] at k

lemma singles_lower {P : Leg m} (hp : Sparse P) (k : ℕ)
    (hk : ∀ i, (supp P i).card ≠ 1 → k ≤ (supp P i).card) :
    k * m ≤ 8 + (k-1)*(singles P).card := by
  have h : (∑ _i : Fin m, k) ≤
      ∑ i : Fin m, ((supp P i).card + (k-1)*(if (supp P i).card = 1 then 1 else 0)) := by
    apply sum_le_sum
    intro i _
    split
    next h => rw [h,mul_one]; omega
    next h => simp [hk i h]
  rw [sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at h
  have c : (∑ _i : Fin m, k) = k*m := by simp [Nat.mul_comm]
  rw [c] at h
  exact h.trans (Nat.add_le_add_right (total hp) _)

lemma single_col [NeZero m] {P : Leg m} {Q : Leg n} (h : links P Q)
    {j : Fin n} (hj : j ∈ singles Q) :
    ∃ a : Word, Q j a ≠ 0 ∧ constantCol P a := by
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hj).2
  have hq : Q j a ≠ 0 := mem_supp.mp (by simp [ha])
  refine ⟨a,hq,(Q j a)⁻¹,inv_ne_zero hq,?_⟩
  intro i
  have hx := h i j
  rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem a (mem_univ _)] at hx
  · rw [transpose_apply] at hx
    exact eq_inv_of_mul_eq_one_left hx
  · intro y _ hy
    have hy' : Q j y = 0 := by
      by_contra g
      have c := mem_supp.mpr g
      simp [ha,hy] at c
    simp [hy']

lemma get_pair [NeZero m] {P : Leg m} {Q : Leg n} (h : links P Q)
    (hq : Sparse Q) (hcard : 1 < (singles Q).card) :
    ∃ a b : Word, a ≠ b ∧ constantCol P a ∧ constantCol P b := by
  obtain ⟨i,j,hi,hj,ij⟩ := one_lt_card_iff.mp hcard
  obtain ⟨a,ha,ca⟩ := single_col h hi
  obtain ⟨b,hb,cb⟩ := single_col h hj
  refine ⟨a,b,?_,ca,cb⟩
  intro e
  subst b
  exact ij (uniqueAt hq a ha hb)

#print axioms unitW
#print axioms walsh_half
end ExactExtraction
