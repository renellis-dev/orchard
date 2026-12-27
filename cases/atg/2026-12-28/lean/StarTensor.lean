import LocalGroup

/- A finite rational tensor specified by a list of entries indexed by C.
The input at a leaf depends only on its own letter. Integer local matrices
describe the numerators after a common dyadic scaling. -/
open Module Submodule Finset
noncomputable section
namespace Orchard.Cover
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {F : Λ → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]
variable {C R J : Type*} [Fintype C] [Fintype J] {D : Λ → Type*}

def images (Y : C → ℤ) (r : C → R) (w : C → Words D)
    (U : J → Words F → R → ℤ) (V : J → ∀ i, F i → D i → ℤ)
    (x y : Words F) : ℤ :=
  ∑ j, ∑ z, U j x (r z) * Y z * ∏ i, V j i (y i) (w z i)

omit [DecidableEq Λ] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
theorem height_images (Y : C → ℤ) (r : C → R) (w : C → Words D)
    (U : J → Words F → R → ℤ) (V : J → ∀ i, F i → D i → ℤ)
    {M H : ℤ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hy : ∀ z, |Y z| ≤ M) (hu : ∀ j x z, |U j x z| ≤ H)
    (hv : ∀ j i x z, |V j i x z| ≤ H)
    (x y : Words F) :
    |images Y r w U V x y| ≤ (Fintype.card J:ℤ) *
      (Fintype.card C * (H*M*H^(Fintype.card Λ))) := by
  unfold images
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [← Finset.card_univ,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro j _
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [← Finset.card_univ,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro z _
  rw [abs_mul,abs_mul]
  apply mul_le_mul _ _ (abs_nonneg _) (mul_nonneg hH hM)
  · exact mul_le_mul (hu _ _ _) (hy _) (abs_nonneg _) hH
  · have aux (s : Finset Λ) : |∏ i ∈ s, V j i (y i) (w z i)| ≤ H^s.card := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.card_insert_of_not_mem hi,pow_succ,abs_mul,mul_comm]
        exact mul_le_mul ih (hv j i (y i) (w z i)) (abs_nonneg _) (pow_nonneg hH _)
    simpa using aux Finset.univ

theorem eval_permuted (Q : Words F → Words F → ℤ)
    (p : ∀ i, F i ≃ F i) (l : ∀ i, F i → Bool) (y : Words F) :
    columnMap Q (fun x => sg F l x *
      (Pi.single y (1:ℚ) : Axl F) (fun i => p i (x i))) =
    sg F l (fun i => (p i).symm (y i)) • asColumn Q (fun i => (p i).symm (y i)) := by
  classical
  let u : Words F := fun i => (p i).symm (y i)
  have h : (fun i => p i (u i)) = y := by funext i; simp [u]
  unfold columnMap
  rw [LinearMap.sum_apply,Finset.sum_eq_single u]
  · simp only [LinearMap.smulRight_apply, LinearMap.proj_apply]
    rw [h,Pi.single_eq_same,mul_one]
  · intro a _ ha
    have hne : (fun i => p i (a i)) ≠ y := by
      intro he
      apply ha
      funext i
      exact (p i).eq_symm_apply.mpr (congrFun he i)
    simp only [LinearMap.smulRight_apply,LinearMap.proj_apply,Pi.single_eq_of_ne hne,
      mul_zero,zero_smul]
  · simp

omit [DecidableEq Λ] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
theorem image_column (Y : C → ℤ) (r : C → R) (w : C → Words D)
    (U : J → Words F → R → ℤ) (V : J → ∀ i, F i → D i → ℤ)
    (y : Words F) :
    asColumn (images Y r w U V) y =
      ∑ j, ∑ z, ((Y z:ℚ) * ∏ i, (V j i (y i) (w z i):ℚ)) •
               (fun x : Words F => (U j x (r z):ℚ)) := by
  funext x
  simp only [asColumn, images, Int.cast_sum, Int.cast_mul, Int.cast_prod,
             Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro z _
  ring


/-- The finite star implication in entry notation. Even the conclusion is
a sum of local images of Y. The original cardinality of J is multiplied
by at most (a*n+1)*(a+B+3). -/
theorem star_tensor {a B c n : ℕ}
    (Y : C → ℤ) (r : C → R) (w : C → Words D)
    (U : J → Words F → R → ℤ) (V : J → ∀ i, F i → D i → ℤ)
    (Z : Words F → Words F → ℤ) (L : Words F → Words F → ℚ) (d : ℚ)
    {M H : ℤ} (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hy : ∀ z, |Y z| ≤ M) (hu : ∀ j x z, |U j x z| ≤ H)
    (hv : ∀ j i x z, |V j i x z| ≤ H)
    (hn : 0 < n) (hc : a+1 ≤ c)
    (hN : Fintype.card (Words F) ≤ 2^(a*n))
    (hB : (Fintype.card J:ℤ) * (Fintype.card C * (H*M*H^(Fintype.card Λ))) ≤
      (2:ℤ)^(B*n))
    (hid : ∀ i j, (if i=j then (1:ℚ) else 0) =
           (images Y r w U V i j:ℚ)/d + (2:ℚ)^(c*n)*(Z i j:ℚ) + L i j)
    (he : ∀ i j, |L i j| ≤ 1/(2:ℚ)^(c*n)) :
    ∃ s : Finset (productGroup F), s.card ≤ (a*n+1)*(a+B+3) ∧
      ∃ (A : s → J → Words F → R → ℚ) (T : s → J → ∀ i, F i → D i → ℚ),
      ∀ x y : Words F, (if x=y then (1:ℚ) else 0) =
        ∑ g : s, ∑ j : J, ∑ z : C, A g j x (r z) * Y z * ∏ i, T g j i (y i) (w z i) := by
  classical
  obtain ⟨s,hs,L0,p,l,h⟩ := star_recovery F (images Y r w U V) Z L d hn hc hN hid he
    (fun i j => (height_images Y r w U V hM hH hy hu hv i j).trans hB)
  let A (g : s) (j : J) (x : Words F) (z : R) :=
    L0 g (fun i => (U j i z:ℚ)) x
  let T (g : s) (j : J) (i : Λ) (y : F i) (z : D i) :=
    let y' := (p g i).symm y
    (if l g i y' then (-1:ℚ) else 1) * (V j i y' z:ℚ)
  refine ⟨s,hs,A,T,?_⟩
  intro x y
  have hh := congrFun (h (Pi.single y 1)) x
  rw [Finset.sum_apply] at hh
  have hxy : (if x=y then (1:ℚ) else 0) = (Pi.single y (1:ℚ) : Axl F) x := by
    by_cases e : x=y
    · subst x; simp
    · simp [e]
  rw [hxy,← hh]
  apply Finset.sum_congr rfl
  intro g _
  change L0 g (columnMap (images Y r w U V) (fun z =>
      sg F (l g) z * (Pi.single y (1:ℚ) : Axl F) (fun i => p g i (z i)))) x = _
  rw [eval_permuted, image_column]
  simp only [map_smul, map_sum, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro z _
  unfold A T sg
  dsimp only
  rw [Finset.prod_mul_distrib]
  ring

/-- A common denominator can be arbitrary, even when input denominators are odd. -/
theorem exponential_recovery_div {a c n g f h m : ℕ}
    (Y : C → ℤ) (r : C → R) (w : C → Words D)
    (U : J → Words F → R → ℤ) (V : J → ∀ i, F i → D i → ℤ)
    (Z : Words F → Words F → ℤ) (L : Words F → Words F → ℚ)
    (hy : ∀ z, |Y z| ≤ (2:ℤ)^(m*n)) (hu : ∀ j x z, |U j x z| ≤ (2:ℤ)^(2*h*n))
    (hv : ∀ j i x z, |V j i x z| ≤ (2:ℤ)^(2*h*n))
    (hn : 0 < n) (hc : a+1 ≤ c)
    (hN : Fintype.card (Words F) ≤ 2^(a*n))
    (hj : Fintype.card J ≤ 2^(g*n)) (hyc : Fintype.card C ≤ 2^(f*n))
    (d : ℚ)
    (hid : ∀ i j, (if i=j then (1:ℚ) else 0) =
           (images Y r w U V i j:ℚ)/d + (2:ℚ)^(c*n)*(Z i j:ℚ) + L i j)
    (he : ∀ i j, |L i j| ≤ 1/(2:ℚ)^(c*n)) :
    ∃ s : Finset (productGroup F), s.card ≤ (a*n+1)*(a+(2*(Fintype.card Λ+1)*h+g+f+m)+3) ∧
      ∃ (A : s → J → Words F → R → ℚ) (T : s → J → ∀ i, F i → D i → ℚ),
      ∀ x y : Words F, (if x=y then (1:ℚ) else 0) =
        ∑ g : s, ∑ j : J, ∑ z : C, A g j x (r z) * Y z * ∏ i, T g j i (y i) (w z i) := by
  apply star_tensor (B:=2*(Fintype.card Λ+1)*h+g+f+m) Y r w U V Z L
    d (by positivity : (0:ℤ) ≤ 2^(m*n))
    (by positivity : (0:ℤ) ≤ 2^(2*h*n)) hy hu hv hn hc hN _ hid he
  have hj' : (Fintype.card J:ℤ) ≤ 2^(g*n) := by exact_mod_cast hj
  have hc' : (Fintype.card C:ℤ) ≤ 2^(f*n) := by exact_mod_cast hyc
  apply le_trans (mul_le_mul hj' (mul_le_mul_of_nonneg_right hc' (by positivity))
    (by positivity) (by positivity))
  rw [← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add]
  apply le_of_eq
  congr 1
  ring

theorem exponential_recovery {a c n g f h m : ℕ}
    (Y : C → ℤ) (r : C → R) (w : C → Words D)
    (U : J → Words F → R → ℤ) (V : J → ∀ i, F i → D i → ℤ)
    (Z : Words F → Words F → ℤ) (L : Words F → Words F → ℚ)
    (hy : ∀ z, |Y z| ≤ (2:ℤ)^(m*n)) (hu : ∀ j x z, |U j x z| ≤ (2:ℤ)^(2*h*n))
    (hv : ∀ j i x z, |V j i x z| ≤ (2:ℤ)^(2*h*n))
    (hn : 0 < n) (hc : a+1 ≤ c)
    (hN : Fintype.card (Words F) ≤ 2^(a*n))
    (hj : Fintype.card J ≤ 2^(g*n)) (hyc : Fintype.card C ≤ 2^(f*n))
    (hid : ∀ i j, (if i=j then (1:ℚ) else 0) =
           (images Y r w U V i j:ℚ)/(2:ℚ)^((Fintype.card Λ+1)*h*n) + (2:ℚ)^(c*n)*(Z i j:ℚ) + L i j)
    (he : ∀ i j, |L i j| ≤ 1/(2:ℚ)^(c*n)) :
    ∃ s : Finset (productGroup F), s.card ≤ (a*n+1)*(a+(2*(Fintype.card Λ+1)*h+g+f+m)+3) ∧
      ∃ (A : s → J → Words F → R → ℚ) (T : s → J → ∀ i, F i → D i → ℚ),
      ∀ x y : Words F, (if x=y then (1:ℚ) else 0) =
        ∑ g : s, ∑ j : J, ∑ z : C, A g j x (r z) * Y z * ∏ i, T g j i (y i) (w z i) := by
  exact exponential_recovery_div Y r w U V Z L hy hu hv hn hc hN hj hyc
    ((2:ℚ)^((Fintype.card Λ+1)*h*n)) hid he

end Orchard.Cover
