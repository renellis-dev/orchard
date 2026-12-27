import RatInput

/- Form larger exact powers before rounding. Only the finitely many base
blocks have to clear arbitrary rational entries. -/
open Filter Finset
noncomputable section
namespace Orchard.Cover

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (F : Λ → Type) [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
    {C R : Type} [Fintype C] {D : Λ → Type}
    (Y : C → ℤ) (r : C → R) (w : C → Words D)

/-- The exact output equals a positive integer times the identity.
The numerator matrices and this integer share the same height rate a. -/
def BoundedExact (n a : ℕ) (b : ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J), 0 < Fintype.card J ∧ (Fintype.card J:ℝ) ≤ b ∧
  ∃ (s : ℕ), 0 < s ∧ s ≤ 2^(a*n) ∧
  ∃ (U : J → Words (Grouped F n) → (Fin n → R) → ℤ)
    (V : J → ∀ i, Grouped F n i → Grouped D n i → ℤ),
    (∀ j x z, |U j x z| ≤ (2:ℤ)^(a*n)) ∧
    (∀ j i x z, |V j i x z| ≤ (2:ℤ)^(a*n)) ∧
    (∀ x y, images (coeffPow Y n) (centerPow r n) (leavesPow w n) U V x y =
         if x = y then (s:ℤ) else 0)

omit [DecidableEq Λ] [∀ i, Fintype (F i)] in
lemma raise_bound {n a a' : ℕ} {b : ℝ} (haa : a ≤ a')
    (h : BoundedExact F Y r w n a b) : BoundedExact F Y r w n a' b := by
  obtain ⟨J,iJ,hJ,hb,s,hs,hs',U,V,hU,hV,hxy⟩ := h
  have he : (2:ℤ)^(a*n) ≤ 2^(a'*n) :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right n haa)
  refine ⟨J,iJ,hJ,hb,s,hs,hs'.trans ?_,U,V,
    fun j x z => (hU j x z).trans he,fun j i x z => (hV j i x z).trans he,hxy⟩
  exact_mod_cast he

lemma bound_entries {I : Type} [Fintype I] (u : I → ℤ) :
    ∃ a : ℕ, ∀ i, |u i| ≤ (2:ℤ)^a := by
  let a := ∑ i, (u i).natAbs
  refine ⟨a,fun i => ?_⟩
  have h : (u i).natAbs ≤ a :=
    single_le_sum (f:=fun j => (u j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [← Int.natCast_natAbs]
  exact_mod_cast h.trans (Nat.lt_two_pow_self (n:=a)).le

lemma clear_block [Fintype R] [∀ i, Fintype (D i)]
    {n : ℕ} (hn : 0 < n) {b : ℝ} (h : ExactBlock F Y r w n b) :
    ∃ a : ℕ, BoundedExact F Y r w n a b := by
  classical
  obtain ⟨J,iJ,hJ,hb,A,T,hxy⟩ := h
  let M := J × Words (Grouped F n) × (Fin n → R)
  let N := J × (Σ i, Grouped F n i × Grouped D n i)
  obtain ⟨d,hd,P,hP⟩ := integerize (fun q : M => A q.1 q.2.1 q.2.2)
  obtain ⟨e,he,Q,hQ⟩ := integerize (fun q : N => T q.1 q.2.1 q.2.2.1 q.2.2.2)
  let U := fun j x z => P (j,x,z)
  let V := fun j i x z => Q (j,⟨i,x,z⟩)
  have hU (j x z) : (U j x z:ℚ) = d * A j x z := hP (j,x,z)
  have hV (j i x z) : (V j i x z:ℚ) = e * T j i x z := hQ (j,⟨i,x,z⟩)
  let s := d * e^(Fintype.card Λ)
  obtain ⟨u,hu⟩ := bound_entries P
  obtain ⟨v,hv⟩ := bound_entries Q
  let a := s+u+v
  have ha := Nat.le_mul_of_pos_right a hn
  refine ⟨a,J,iJ,hJ,hb,s,mul_pos hd (pow_pos he _),?_,U,V,?_,?_,?_⟩
  · apply le_trans _ (Nat.lt_two_pow_self (n:=a*n)).le
    unfold a at *
    omega
  · intro j x z
    exact (hu (j,x,z)).trans (pow_le_pow_right₀ (by norm_num) (by unfold a at *; omega))
  · intro j i x z
    exact (hv (j,⟨i,x,z⟩)).trans (pow_le_pow_right₀ (by norm_num) (by unfold a at *; omega))
  · intro x y
    apply Int.cast_injective (α:=ℚ)
    have heq : Int.cast (R:=ℚ) (if x=y then (s:ℤ) else 0) =
       (s:ℚ) * (if x=y then (1:ℚ) else 0) := by split <;> simp
    rw [heq, hxy]
    simp only [images, Int.cast_sum, Int.cast_mul, Int.cast_prod, hU, hV, prod_mul_distrib,
               prod_const, card_univ, s, Nat.cast_mul, Nat.cast_pow, mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro z _
    ring
def front {I : Type} (n m : ℕ) (z : Fin (n+m) → I) : Fin n → I :=
  fun p => z (Fin.castAdd m p)
def back {I : Type} (n m : ℕ) (z : Fin (n+m) → I) : Fin m → I :=
  fun p => z (Fin.natAdd n p)
def firstWords (n m : ℕ) (x : Words (Grouped F (n+m))) : Words (Grouped F n) :=
  fun i => front n m (x i)
def lastWords (n m : ℕ) (x : Words (Grouped F (n+m))) : Words (Grouped F m) :=
  fun i => back n m (x i)

omit [Fintype Λ] [DecidableEq Λ] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
lemma join_injective (n m : ℕ) (x y : Words (Grouped F (n+m)))
    (h₁ : firstWords F n m x = firstWords F n m y)
    (h₂ : lastWords F n m x = lastWords F n m y) : x = y := by
  funext i p
  exact Fin.addCases (m:=n) (n:=m) (motive:=fun j => x i j = y i j)
    (fun j => congrFun (congrFun h₁ i) j)
    (fun j => congrFun (congrFun h₂ i) j) p

lemma word_sum (n m : ℕ) (f : (Fin (n+m) → C) → ℤ) :
    ∑ z, f z = ∑ z, ∑ z', f (Fin.append z z') := by
  rw [← (Fin.appendEquiv n m).sum_comp f, Fintype.sum_prod_type]
  rfl

omit [Fintype C] in
lemma coeff_append (n m : ℕ) (z : Fin n → C) (z' : Fin m → C) :
    coeffPow Y (n+m) (Fin.append z z') = coeffPow Y n z * coeffPow Y m z' := by
  unfold coeffPow
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

lemma bounded_product {a n m : ℕ} {u v : ℤ}
    (hu : |u| ≤ (2:ℤ)^(a*n)) (hv : |v| ≤ (2:ℤ)^(a*m)) :
    |u*v| ≤ (2:ℤ)^(a*(n+m)) := by
  rw [abs_mul, Nat.mul_add, pow_add]
  exact mul_le_mul hu hv (abs_nonneg _) (by positivity)

omit [DecidableEq Λ] [∀ i, Fintype (F i)] in
theorem append_blocks {n m a : ℕ} {b b' : ℝ}
    (h : BoundedExact F Y r w n a b)
    (h' : BoundedExact F Y r w m a b') :
    BoundedExact F Y r w (n+m) a (b*b') := by
  obtain ⟨J,iJ,hJ,hb,s,hs,hs',U,V,hU,hV,hxy⟩ := h
  obtain ⟨K,iK,hK,hb',t,ht,ht',P,Q,hP,hQ,hxy'⟩ := h'
  let A := fun (j : J × K) x z =>
    U j.1 (firstWords F n m x) (front n m z) * P j.2 (lastWords F n m x) (back n m z)
  let T := fun (j : J × K) i (x : Grouped F (n+m) i) (z : Grouped D (n+m) i) =>
    V j.1 i (front n m x) (front n m z) * Q j.2 i (back n m x) (back n m z)
  refine ⟨J × K,inferInstance,?_,?_,s*t,Nat.mul_pos hs ht,?_,A,T,?_,?_,?_⟩
  · rw [Fintype.card_prod]
    exact Nat.mul_pos hJ hK
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul hb hb' (by positivity) (le_trans (by positivity) hb)
  · rw [Nat.mul_add,pow_add]
    exact Nat.mul_le_mul hs' ht'
  · intro j x z
    exact bounded_product (hU _ _ _) (hP _ _ _)
  · intro j i x z
    exact bounded_product (hV _ _ _ _) (hQ _ _ _ _)
  · intro x y
    have heq :
        images (coeffPow Y n) (centerPow r n) (leavesPow w n)
            U V (firstWords F n m x) (firstWords F n m y) *
        images (coeffPow Y m) (centerPow r m) (leavesPow w m)
            P Q (lastWords F n m x) (lastWords F n m y) =
        if x=y then ((s*t:ℕ):ℤ) else 0 := by
      rw [hxy,hxy',Nat.cast_mul]
      by_cases hx : x = y
      · simp [hx]
      · by_cases hf : firstWords F n m x = firstWords F n m y
        · have hl := mt (join_injective F n m x y hf) hx
          simp [hx,hl]
        · simp [hx,hf]
    rw [← heq]
    unfold images
    rw [Fintype.sum_prod_type, sum_mul_sum]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    rw [word_sum n m, sum_mul_sum]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro z' _
    rw [coeff_append]
    dsimp only [A,T]
    unfold firstWords lastWords front back centerPow leavesPow
    simp only [Fin.append_left, Fin.append_right, prod_mul_distrib]
    ring
/-- From all sufficiently large powers, choose the finitely many lengths
N,...,2N. Concatenation gives a uniform height for the same copy bound,
with no further slack. -/
theorem uniform_block [Fintype R] [∀ i, Fintype (D i)]
    {γ : ℝ} (h : ∀ᶠ n : ℕ in atTop, ExactBlock F Y r w n ((2:ℝ)^(γ*n))) :
    ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, BoundedExact F Y r w n a ((2:ℝ)^(γ*n)) := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.and (eventually_gt_atTop 0))
  have hn := (hN N le_rfl).2
  let I := {j : ℕ // N ≤ j ∧ j ≤ 2*N}
  have aux (i : I) : ∃ a, BoundedExact F Y r w i.1 a ((2:ℝ)^(γ*i.1)) :=
    clear_block F Y r w (hN i.1 i.2.1).2 (hN i.1 i.2.1).1
  choose A hA using aux
  let S := Finset.Icc N (2*N)
  letI : Fintype I := Fintype.ofFinset S (by intro j; exact Finset.mem_Icc)
  let a := ∑ i, A i
  have start (i : ℕ) (hi : N ≤ i) (hi' : i ≤ 2*N) :
      BoundedExact F Y r w i a ((2:ℝ)^(γ*i)) := by
    let j : I := ⟨i,hi,hi'⟩
    have hj : A j ≤ a := single_le_sum (f:=A) (fun _ _ => Nat.zero_le _) (mem_univ j)
    exact raise_bound F Y r w hj (hA j)
  refine ⟨a,eventually_atTop.mpr ⟨N,?_⟩⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn'
    by_cases hle : n ≤ 2*N
    · exact start _ hn' hle
    · have hpre := start N le_rfl (by omega)
      have hrest := ih (n-N) (by omega) (by omega)
      have hboth := append_blocks F Y r w hpre hrest
      rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← mul_add,
          ← Nat.cast_add, Nat.add_sub_of_le hn'] at hboth
      exact hboth

end Orchard.Cover
