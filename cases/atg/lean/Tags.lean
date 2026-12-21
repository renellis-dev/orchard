import Walsh

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ExactExtraction
variable {m n : ℕ}


/-- A normalized row signature for a given choice of singleton columns. -/
def tag (a b c d x : Word) : Word :=
  (if parity x a = parity x b then 0 else 1) +
  (if parity x a = parity x c then 0 else 2) +
  (if parity x a = parity x d then 0 else 4)

abbrev Form := ℚ × ℚ × ℚ × ℚ

def evaluate (l : Form) (s t u v : ℚ) : ℚ :=
  s*l.1 + t*l.2.1 + u*l.2.2.1 + v*l.2.2.2

def wordForm (l : Form) (a b c d x : Word) :=
  evaluate l (W x a) (W x b) (W x c) (W x d)

def cubeForm (l : Form) (y : Word) := evaluate l 1 (W y 1) (W y 2) (W y 4)

def small (a b c d : Word) (l : Form) :=
   (nz (wordForm l a b c d)).card ≤ 2

instance (a b c d : Word) (l : Form) : Decidable (small a b c d l) := by
  unfold small; infer_instance

lemma four_columns {P : Leg 3} {Q : Leg 6} (hq : Sparse Q) (h : links P Q) :
    ∃ a b c d : Word, a < b ∧ b < c ∧ c < d ∧ constantCol P a ∧ constantCol P b ∧
      constantCol P c ∧ constantCol P d := by
  classical
  have hf := full_right h
  have hh := singles_lower hq 2 (fun i hne => by have k := hf i; omega)
  let S := univ.filter (constantCol P)
  have hle : (singles Q).card ≤ S.card := by
    have pick : ∀ j : Fin 6, ∃ a : Word, j ∈ singles Q → Q j a ≠ 0 ∧ constantCol P a := by
      intro j
      by_cases hj : j ∈ singles Q
      · obtain ⟨a,ha⟩ := single_col h hj
        exact ⟨a, fun _ => ha⟩
      exact ⟨0,fun g => False.elim (hj g)⟩
    choose f hf' using pick
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _, (hf' i hi).2⟩
    · intro i hi j hj e
      exact uniqueAt hq (f i) (hf' i hi).1 (e.symm ▸ (hf' j hj).1)
  let g := S.orderEmbOfFin (rfl : S.card = S.card)
  have hg (i : Fin S.card) : constantCol P (g i) :=
    (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl i)).2
  refine ⟨g ⟨0, by omega⟩,g ⟨1,by omega⟩,g ⟨2,by omega⟩,g ⟨3,by omega⟩,
    g.strictMono ?_,g.strictMono ?_,g.strictMono ?_,hg _,hg _,hg _,hg _⟩ <;> exact Nat.lt_succ_self _

lemma eval_mass {P : Leg 3} {a b c d : Word} {s t u v : ℚ}
    (hs : ∀ i, (P * W) i a = s) (ht : ∀ i, (P * W) i b = t)
    (hu : ∀ i, (P * W) i c = u) (hv : ∀ i, (P * W) i d = v)
    (l : Form) (i : Fin 3) :
    readMass P (wordForm l a b c d) i = evaluate l s t u v := by
  rw [← hs i, ← ht i, ← hu i, ← hv i]
  simp only [readMass,wordForm,evaluate,Matrix.mul_apply, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, mul_assoc]

lemma normalized (a b c d x : Word) (l : Form) :
    wordForm l a b c d x = W x a * cubeForm l (tag a b c d x) := by
  have co : ∀ A B C D : Bool, let y : Word :=
      (if A = B then 0 else 1) + (if A = C then 0 else 2) + (if A = D then 0 else 4)
    (if B then (-1:ℚ) else 1) = (if A then (-1:ℚ) else 1) * W y 1 ∧
    (if C then (-1:ℚ) else 1) = (if A then (-1:ℚ) else 1) * W y 2 ∧
    (if D then (-1:ℚ) else 1) = (if A then (-1:ℚ) else 1) * W y 4 := by decide +kernel
  obtain ⟨b1,c1,d1⟩ := co (parity x a) (parity x b) (parity x c) (parity x d)
  change W x b = W x a * W (tag a b c d x) 1 at b1
  change W x c = W x a * W (tag a b c d x) 2 at c1
  change W x d = W x a * W (tag a b c d x) 4 at d1
  simp only [wordForm, cubeForm, evaluate, b1,c1,d1]
  ring

/-- Every ordered choice of four frequencies is either a full cube of signs
or gives four short linear combinations, each supported on at most two words. -/
lemma dichotomy : ∀ a b c d : Word, a < b → b < c → c < d →
    (∀ x y : Word, tag a b c d x = tag a b c d y → x = y) ∨
    (small a b c d (1,1,1,1) ∧ small a b c d (1,1,-1,-1) ∧
      small a b c d (1,-1,1,-1) ∧ small a b c d (1,-1,-1,1)) := by
  decide +kernel

lemma tag_injective {P : Leg 3} (hp : Sparse P) {a b c d : Word}
    (ab : a < b) (bc : b < c) (cd : c < d)
    {s t u v : ℚ} (ns : s ≠ 0)
    (hs : ∀ i, (P * W) i a = s) (ht : ∀ i, (P * W) i b = t)
    (hu : ∀ i, (P * W) i c = u) (hv : ∀ i, (P * W) i d = v) :
    Function.Injective (tag a b c d) := by
  rcases dichotomy a b c d ab bc cd with h|⟨h1,h2,h3,h4⟩
  · exact fun {x y} e => h x y e
  have short (l : Form) (e : small a b c d l) : evaluate l s t u v = 0 := by
    by_contra hn
    have hm : ∀ i, readMass P (wordForm l a b c d) i ≠ 0 := by
      intro i; rwa [eval_mass hs ht hu hv]
    have lt := (hitbounds hp hm).1.trans e
    omega
  have e1 := short _ h1
  have e2 := short _ h2
  have e3 := short _ h3
  have e4 := short _ h4
  simp only [evaluate] at e1 e2 e3 e4
  exact False.elim (ns (by linarith))

#print axioms tag_injective
end ExactExtraction
