import Parallel

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Readable

variable {R I X Y J K U V : Type} [Fintype R] [DecidableEq R]

/-- Substitute the maps of the next round into a completed exact identity.
In particular the three returned indices a,b,c are summed independently. -/
lemma substitute [Fintype I] (u : I → ℚ) (A B C : I → R → ℚ)
    (ok : Prop) [Decidable ok]
    (eq : ∀ r s g, (∑ i, u i * A i r * B i s * C i g) =
        if r=s ∧ r=g ∧ ok then 1 else 0)
    (k : ℚ) (a b c : R → ℚ) :
    (∑ i, u i * k * (∑ r, A i r * a r) * (∑ s, B i s * b s) * (∑ g, C i g * c g)) =
      if ok then ∑ r, k * a r * b r * c r else 0 := by
  let h (i : I) (z : R × R × R) :=
    (u i * A i z.1 * B i z.2.1 * C i z.2.2) * (k * a z.1 * b z.2.1 * c z.2.2)
  have part (i : I) :
      u i * k * (∑ r, A i r * a r) * (∑ s, B i s * b s) * (∑ g, C i g * c g) =
      ∑ z, h i z := by
    simp only [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul_sum, Finset.sum_mul, h]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2
      ext
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro r _
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro g _
    ring
  simp_rw [part]
  rw [Finset.sum_comm]
  have simpH (z : R × R × R) :
      ∑ i, h i z = if z.1=z.2.1 ∧ z.1=z.2.2 ∧ ok then
        k * a z.1 * b z.2.1 * c z.2.2 else 0 := by
    unfold h
    rw [← Finset.sum_mul, eq, ite_mul, one_mul, zero_mul]
  simp_rw [simpH]
  by_cases hc : ok
  · simp [Fintype.sum_prod_type, hc, ite_and, Finset.sum_ite_irrel]
  · simp [hc]

variable [Fintype X] [DecidableEq X] [Fintype J] [Fintype K]
  [Fintype U] [DecidableEq U]

lemma step_fuel (C : X → Y → ℚ) (e : K ≃ J) (h : Step C R J) : Step C R K := by
  obtain ⟨a,b,c,hs⟩ := h
  let f := Equiv.prodCongr (Equiv.refl R) e
  refine ⟨a ∘ f,b ∘ f,c ∘ f,fun y r s g v w => ?_⟩
  exact (f.sum_comp (fun i => ∑ x, C x y * a i x r v * b i x s w * c i y g)).trans
    (hs y r s g v w)

lemma step_equiv {C : X → Y → ℚ} {D : U → V → ℚ} (e : U ≃ X) (f : V → Y)
    (eq : ∀ x y, D x y = C (e x) (f y)) (h : Step C R J) : Step D R J := by
  obtain ⟨a,b,c,hs⟩ := h
  refine ⟨fun i x r v => a i (e x) r (e v),
    fun i x r v => b i (e x) r (e v), fun i y g => c i (f y) g,?_⟩
  intro y r s g v w
  have ht := hs (f y) r s g (e v) (e w)
  simp only [Equiv.apply_eq_iff_eq] at ht
  rw [← ht]
  apply sum_congr rfl
  intro i _
  apply Fintype.sum_equiv e
  intro x
  rw [eq]

def pairWeight (C : X → Y → ℚ) (D : U → V → ℚ) (x : X × U) (y : Y × V) :=
  C x.1 y.1 * D x.2 y.2

lemma compose {C : X → Y → ℚ} {D : U → V → ℚ} (hc : Step C R J) (hd : Step D R K) :
    Step (pairWeight C D) R (J × K) := by
  obtain ⟨a,b,c,hc⟩ := hc
  obtain ⟨a',b',c',hd⟩ := hd
  let A (e : R × J × K) (x : X × U) (r : R) (v : X × U) :=
    ∑ i, a (e.1,e.2.1) x.1 i v.1 * a' (i,e.2.2) x.2 r v.2
  let B (e : R × J × K) (x : X × U) (s : R) (w : X × U) :=
    ∑ i, b (e.1,e.2.1) x.1 i w.1 * b' (i,e.2.2) x.2 s w.2
  let E (e : R × J × K) (y : Y × V) (g : R) :=
    ∑ i, c (e.1,e.2.1) y.1 i * c' (i,e.2.2) y.2 g
  refine ⟨A,B,E,?_⟩
  intro y r s g v w
  let part (e : R × J × K) (x : X × U) :=
    pairWeight C D x y * A e x r v * B e x s w * E e y g
  let term (u : K × U) (j : (R × J) × X) :=
    part (j.1.1,j.1.2,u.1) (j.2,u.2)
  let out (u : K × U) (i : R) :=
    D u.2 y.2 * a' (i,u.1) u.2 r v.2 * b' (i,u.1) u.2 s w.2 * c' (i,u.1) y.2 g
  have ev (u : K × U) : ∑ j, term u j = if v.1=w.1 then ∑ i, out u i else 0 := by
    apply substitute
      (I := (R × J) × X)
      (fun j => C j.2 y.1)
      (fun j i => a j.1 j.2 i v.1)
      (fun j i => b j.1 j.2 i w.1)
      (fun j i => c j.1 y.1 i)
      (v.1=w.1) _ (D u.2 y.2)
      (fun i => a' (i,u.1) u.2 r v.2)
      (fun i => b' (i,u.1) u.2 s w.2)
      (fun i => c' (i,u.1) y.2 g)
    intro i j k
    rw [Fintype.sum_prod_type]
    exact hc y.1 i j k v.1 w.1
  have hsum : (∑ e, ∑ x, part e x) = ∑ u, ∑ j, term u j := by
    let e : ((K × U) × (R × J) × X) ≃ (R × J × K) × X × U :=
      { toFun := fun z => ((z.2.1.1,z.2.1.2,z.1.1),z.2.2,z.1.2)
        invFun := fun z => ((z.1.2.2,z.2.2),(z.1.1,z.1.2.1),z.2.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have eh := e.sum_comp (fun z => part z.1 z.2)
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type (fun z => part z.1 z.2)] at eh
    exact eh.symm
  rw [hsum]
  simp_rw [ev]
  rw [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_comm]
  have final : (∑ i, ∑ u, out u i) = if r=s ∧ r=g ∧ v.2=w.2 then 1 else 0 := by
    have e := hd y.2 r s g v.2 w.2
    rw [Fintype.sum_prod_type] at e
    simp only [Fintype.sum_prod_type,out]
    exact e
  rw [final]
  simp only [Prod.ext_iff]
  by_cases he : v.1 = w.1 <;> simp [he]

def split (n : ℕ) (X : Type) : Words (n+1) X ≃ X × Words n X where
  toFun x := (x 0,fun i => x i.succ)
  invFun x := Fin.cons x.1 x.2
  left_inv x := by
    funext i
    cases i using Fin.cases <;> simp
  right_inv x := by simp

theorem rounds (m : ℕ) {C : X → Y → ℚ} (hc : Step C R J) :
    Step (copies m C) R (Words m J) := by
  induction m with
  | zero =>
    refine ⟨fun i _ r _ => if i.1 = r then 1 else 0,
            fun i _ s _ => if i.1 = s then 1 else 0,
            fun i _ g => if i.1 = g then 1 else 0,?_⟩
    intro y r s g v w
    have ev : v = w := Subsingleton.elim _ _
    simp [Fintype.sum_prod_type,copies,ev,ite_mul,ite_and]
    by_cases eg : g = r
    · subst g; simp
    · simp [eg, Ne.symm eg]
  | succ m ih =>
    apply step_fuel _ (split m J)
    apply step_equiv (C := pairWeight C (copies m C)) (split m X) (split m Y) _ (compose hc ih)
    intro x y
    unfold copies
    rw [Fin.prod_univ_succ]
    rfl

#print axioms substitute
#print axioms compose
#print axioms rounds
end Readable
