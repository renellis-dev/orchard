import TwoError
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Group.Subgroup.Basic

/- The acting group is explicitly the products of local permutations
with local sign changes. There is no joint leaf operation. -/
open Module Submodule Finset
noncomputable section
namespace Orchard.Cover
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable (F : Λ → Type*) [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

abbrev Words := ∀ i, F i
abbrev Axl := Coord (Words F)
abbrev CoordIso := Axl F ≃ₗ[ℚ] Axl F

def sg (s : ∀ i, F i → Bool) (x : Words F) : ℚ :=
  ∏ i, if s i (x i) then (-1:ℚ) else 1

omit [DecidableEq Λ] [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] in
lemma sg_sq (s : ∀ i, F i → Bool) (x : Words F) : sg F s x * sg F s x = 1 := by
  unfold sg
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split <;> norm_num

def productGroup : Subgroup (CoordIso F) where
  carrier := {g | ∃ (p : ∀ i, F i ≃ F i) (s : ∀ i, F i → Bool),
      ∀ v x, g v x = sg F s x * v (fun i => p i (x i))}
  one_mem' := by
    refine ⟨fun _ => Equiv.refl _,fun _ _ => false,?_⟩
    intro v x
    simp [sg]
  mul_mem' := by
    rintro g h ⟨p,s,hg⟩ ⟨q,t,hh⟩
    refine ⟨fun i => (p i).trans (q i),
      fun i x => xor (s i x) (t i (p i x)),?_⟩
    intro v x
    change g (h v) x = _
    rw [hg,hh, ← mul_assoc]
    congr 1
    unfold sg
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    cases hs : s i (x i) <;> cases ht : t i (p i (x i)) <;> simp [hs,ht]
  inv_mem' := by
    rintro g ⟨p,s,hg⟩
    refine ⟨fun i => (p i).symm,fun i a => s i ((p i).symm a),?_⟩
    intro v x
    let y : Words F := fun i => (p i).symm (x i)
    have hy : (fun i => p i (y i)) = x := by funext i; simp [y]
    have he := hg (g.symm v) y
    rw [g.apply_symm_apply,hy] at he
    change g.symm v x = sg F s y * v y
    rw [he,← mul_assoc,sg_sq,one_mul]

omit [DecidableEq Λ] [∀ i, DecidableEq (F i)] in
lemma group_finite : Finite (productGroup F) := by
  classical
  have h (g : productGroup F) :
      ∃ (p : ∀ i, F i → F i) (s : ∀ i, F i → Bool),
        ∀ v x, g.val v x = sg F s x * v (fun i => p i (x i)) := by
    obtain ⟨p,s,hp⟩ := g.property
    exact ⟨fun i => p i,s,hp⟩
  choose p s hps using h
  let f := fun g : productGroup F => (p g,s g)
  have hf : Function.Injective f := by
    intro g u hgu
    have hp : p g = p u := congrArg Prod.fst hgu
    have hs : s g = s u := congrArg Prod.snd hgu
    apply Subtype.ext
    apply LinearEquiv.ext
    intro v
    funext x
    rw [hps,hps,hp,hs]
  exact Finite.of_injective f hf

def flipLetters (x y : Words F) : CoordIso F where
  toFun v a := v (fun i => Equiv.swap (x i) (y i) (a i))
  invFun v a := v (fun i => Equiv.swap (x i) (y i) (a i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by funext a; simp
  right_inv v := by funext a; simp

omit [DecidableEq Λ] [∀ i, Fintype (F i)] in
lemma can_move : moves (productGroup F).subtype := by
  classical
  intro x y
  have h : flipLetters F x y ∈ productGroup F := by
    refine ⟨fun i => Equiv.swap (x i) (y i),fun _ _ => false,?_⟩
    intro v a
    simp [flipLetters,sg]
  refine ⟨⟨_,h⟩,?_⟩
  change flipLetters F x y (Pi.single x 1) = Pi.single y 1
  funext a
  change (Pi.single x (1:ℚ) : Axl F) (fun i => Equiv.swap (x i) (y i) (a i)) = (Pi.single y 1 : Axl F) a
  by_cases he : a=y
  · subst a
    have he' : (fun i => Equiv.swap (x i) (y i) (y i)) = x := by funext i; simp
    rw [he']
    simp
  · have hne : (fun i => Equiv.swap (x i) (y i) (a i)) ≠ x := by
      intro h'
      apply he
      funext i
      have hc := congrArg (Equiv.swap (x i) (y i)) (congrFun h' i)
      simpa using hc
    rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne he]

def changeSign (s : ∀ i, F i → Bool) : CoordIso F where
  toFun v x := sg F s x * v x
  invFun v x := sg F s x * v x
  map_add' u v := by funext x; simp [mul_add]
  map_smul' c v := by funext x; simp [mul_left_comm]
  left_inv v := by funext x; simp [← mul_assoc,sg_sq]
  right_inv v := by funext x; simp [← mul_assoc,sg_sq]

omit [∀ i, Fintype (F i)] in
lemma can_separate : signs (productGroup F).subtype := by
  classical
  intro x y hne
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hne (funext h)
  let s : ∀ j, F j → Bool := fun j v => decide (j=i ∧ v=y j)
  have h : changeSign F s ∈ productGroup F := by
    refine ⟨fun i => Equiv.refl _,s,?_⟩
    intro v a
    rfl
  refine ⟨⟨_,h⟩,?_⟩
  intro v
  have hs (z : Words F) : sg F s z = if z i = y i then -1 else 1 := by
    unfold sg
    rw [Finset.prod_eq_single i]
    · simp [s]
    · intro j _ hj
      simp [s,hj]
    · simp
  change sg F s x * v x = v x ∧ sg F s y * v y = -v y ∧
         ∀ k, v k = 0 → sg F s k * v k = 0
  simp [hs,hi]
  intro k hk
  simp [hk]


/-- Full finite recovery at linear overhead from the cleared matrix equation.
The local operations on the leaves are products of signed permutations.
The maps A on the combined centre are arbitrary rational matrices. -/
theorem star_recovery {a B c n : ℕ}
    (Q Z : Words F → Words F → ℤ) (L : Words F → Words F → ℚ) (d : ℚ)
    (hn : 0 < n) (hc : a+1 ≤ c)
    (hN : Fintype.card (Words F) ≤ 2^(a*n))
    (hid : ∀ i j, (if i=j then (1:ℚ) else 0) =
           (Q i j:ℚ)/d + (2:ℚ)^(c*n)*(Z i j:ℚ) + L i j)
    (he : ∀ i j, |L i j| ≤ 1/(2:ℚ)^(c*n))
    (hq : ∀ i j, |Q i j| ≤ (2:ℤ)^(B*n)) :
    ∃ s : Finset (productGroup F), s.card ≤ (a*n+1)*(a+B+3) ∧
      ∃ (A : s → Axl F →ₗ[ℚ] Axl F) (p : s → ∀ i, F i ≃ F i) (l : s → ∀ i, F i → Bool),
      ∀ v : Axl F, (∑ g : s, A g (columnMap Q (fun x =>
        (∏ i, if l g i (x i) then (-1:ℚ) else 1) * v (fun i => p g i (x i))))) = v := by
  classical
  letI := group_finite F
  letI := Fintype.ofFinite (productGroup F)
  obtain ⟨s,hs,A,hA⟩ := two_error_recovery (productGroup F).subtype
    (can_move F) (can_separate F) Q Z L d hn hc hN hid he hq
  have hh (g : s) : ∃ (p : ∀ i, F i ≃ F i) (l : ∀ i, F i → Bool),
      ∀ v x, g.val.val.symm v x = sg F l x * v (fun i => p i (x i)) :=
    (productGroup F).inv_mem g.val.property
  choose p l hp using hh
  refine ⟨s,hs,A,p,l,?_⟩
  intro v
  have hu := LinearMap.congr_fun hA v
  rw [LinearMap.sum_apply,LinearMap.id_apply] at hu
  refine Eq.trans ?_ hu
  apply Finset.sum_congr rfl
  intro g _
  change A g (columnMap Q _) = A g (columnMap Q (g.val.val.symm v))
  apply congrArg (A g)
  apply congrArg (columnMap Q)
  funext x
  exact (hp g v x).symm

end Orchard.Cover
