import Walsh

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ExactExtraction
variable {m n : ℕ}


/-- A set of cube vertices is encoded by its eight bits, read from the low end. -/
def rich (f : Word → Fin 3) (mask : ℕ) : Prop :=
  ∀ c : Fin 3, ∃ x : Word, mask.testBit x.val ∧ f x = c

instance (f : Word → Fin 3) (mask : ℕ) : Decidable (rich f mask) := by unfold rich; infer_instance

def requirements : List (ℕ × ℕ) := [
  (85,170),
  (51,204),
  (15,240),
  (153,102),
  (165,90),
  (195,60),
  (233,151),
  (214,107),
  (182,109),
  (121,158),
  (107,151),
  (214,233),
  (158,109),
  (121,182),
  (109,151),
  (182,233),
  (158,107),
  (121,214),
  (121,151),
  (158,233),
  (182,107),
  (109,214),
  (233,127),
  (214,191),
  (182,223),
  (121,239),
  (158,247),
  (109,251),
  (107,253),
  (151,254)]


/-- Each colour class has an eight-bit incidence mask. -/
def bits (f : Word → Fin 3) (i : Fin 3) : ℕ :=
  (if f 0 = i then 1 else 0) ||| (if f 1 = i then 2 else 0) |||
  (if f 2 = i then 4 else 0) ||| (if f 3 = i then 8 else 0) |||
  (if f 4 = i then 16 else 0) ||| (if f 5 = i then 32 else 0) |||
  (if f 6 = i then 64 else 0) ||| (if f 7 = i then 128 else 0)

lemma setbit (f : Word → Fin 3) (i : Fin 3) (x : Word) (h : f x = i) :
    (bits f i).testBit x.val = true := by
  fin_cases x
  · change f 0 = i at h
    change (bits f i).testBit 0 = true
    simp [bits,h,Nat.testBit_or, show Nat.testBit 1 0 = true by decide]
  · change f 1 = i at h
    change (bits f i).testBit 1 = true
    simp [bits,h,Nat.testBit_or, show Nat.testBit 2 1 = true by decide]
  · change f 2 = i at h
    change (bits f i).testBit 2 = true
    simp [bits,h,Nat.testBit_or, show Nat.testBit 4 2 = true by decide]
  · change f 3 = i at h
    change (bits f i).testBit 3 = true
    simp [bits,h,Nat.testBit_or, show Nat.testBit 8 3 = true by decide]
  · change f 4 = i at h
    change (bits f i).testBit 4 = true
    simp [bits,h,Nat.testBit_or, show Nat.testBit 16 4 = true by decide]
  · change f 5 = i at h
    change (bits f i).testBit 5 = true
    simp [bits,h,Nat.testBit_or, show Nat.testBit 32 5 = true by decide]
  · change f 6 = i at h
    change (bits f i).testBit 6 = true
    simp [bits,h,Nat.testBit_or, show Nat.testBit 64 6 = true by decide]
  · change f 7 = i at h
    change (bits f i).testBit 7 = true
    simp [bits,h,Nat.testBit_or, show Nat.testBit 128 7 = true by decide]

def allThree (a b c mask : ℕ) : Bool :=
  ((a &&& mask) != 0) && ((b &&& mask) != 0) && ((c &&& mask) != 0)

lemma three (f : Word → Fin 3) {mask : ℕ} (h : rich f mask) :
    allThree (bits f 0) (bits f 1) (bits f 2) mask := by
  have g (i : Fin 3) : (bits f i &&& mask) ≠ 0 := by
    obtain ⟨x,hx,hf⟩ := h i
    intro he
    have d := congrArg (fun k : ℕ => k.testBit x.val) he
    simp [Nat.testBit_and, setbit f i x hf, hx] at d
  simp [allThree,g]

def accept (a b c : ℕ) : Bool :=
  requirements.all (fun p => allThree a b c p.1 || allThree a b c p.2)

def acceptColor (f : Word → Fin 3) := accept (bits f 0) (bits f 1) (bits f 2)

private lemma piece0 : ∀ c d e f g h : Fin 3,
    acceptColor ![0,0,c,d,e,f,g,h] = false := by decide +kernel

private lemma piece1 : ∀ c d e f g h : Fin 3,
    acceptColor ![0,1,c,d,e,f,g,h] = false := by decide +kernel

private lemma piece2 : ∀ c d e f g h : Fin 3,
    acceptColor ![0,2,c,d,e,f,g,h] = false := by decide +kernel

private lemma piece3 : ∀ c d e f g h : Fin 3,
    acceptColor ![1,0,c,d,e,f,g,h] = false := by decide +kernel

private lemma piece4 : ∀ c d e f g h : Fin 3,
    acceptColor ![1,1,c,d,e,f,g,h] = false := by decide +kernel

private lemma piece5 : ∀ c d e f g h : Fin 3,
    acceptColor ![1,2,c,d,e,f,g,h] = false := by decide +kernel

private lemma piece6 : ∀ c d e f g h : Fin 3,
    acceptColor ![2,0,c,d,e,f,g,h] = false := by decide +kernel

private lemma piece7 : ∀ c d e f g h : Fin 3,
    acceptColor ![2,1,c,d,e,f,g,h] = false := by decide +kernel

private lemma piece8 : ∀ c d e f g h : Fin 3,
    acceptColor ![2,2,c,d,e,f,g,h] = false := by decide +kernel

lemma noColor (f : Word → Fin 3) : acceptColor f = false := by
  have no : ∀ a b c d e f g h : Fin 3, acceptColor ![a,b,c,d,e,f,g,h] = false := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact piece0
    · exact piece1
    · exact piece2
    · exact piece3
    · exact piece4
    · exact piece5
    · exact piece6
    · exact piece7
    · exact piece8
  have eq : ![f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7] = f := by
    funext x
    fin_cases x <;> rfl
  simpa only [eq] using no (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7)

#print axioms noColor
end ExactExtraction
