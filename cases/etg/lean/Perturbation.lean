import Stability

/-! A family of admissible perturbations on three labels. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Orchard
variable {V : Type}

def elastic (z : ℝ) (i j : Hue) : ℝ :=
  if i = j then 0 else if i = 1 ∨ j = 1 then 9*z else 36*z*(1-z)
def elasticDist (z : ℝ) (l : V → Hue) : Dist V := fun a b => elastic z (l a) (l b)
def sFactor (z : ℝ) (i : Hue) := if i = 1 then (1:ℝ) else 1-2*z

theorem kernel_var (z : ℝ) (a b : Hue) : 9 - 2*elastic z a b =
    9*(sFactor z a*sFactor z b) + 36*z*(1-z)*((second a:ℝ)*second b) := by
  have tr : ∀ i : Hue, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  have h01 : (0:Hue) ≠ 1 := by decide
  have h02 : (0:Hue) ≠ 2 := by decide
  have h12 : (1:Hue) ≠ 2 := by decide
  rcases tr a with rfl | rfl | rfl <;> rcases tr b with rfl | rfl | rfl <;>
    simp [elastic,sFactor,second,h01,h02,h12,Ne.symm h01,Ne.symm h02,Ne.symm h12] <;> ring

def moment (f : Hue → ℝ) (l : V → Hue) (r : Cloud V) :=
  (r.map fun a => a.2*f (l a.1)).sum

theorem energy_var (z : ℝ) (l : V → Hue) (r s : Cloud V) :
    energy (elasticDist z l) r s =
    9*moment (sFactor z) l r*moment (sFactor z) l s +
      36*z*(1-z)*signedSum second l r*signedSum second l s := by
  have hi (a : V × ℝ) :
      (s.map fun b => a.2*b.2*(9-2*elasticDist z l a.1 b.1)).sum =
        9*a.2*sFactor z (l a.1)*moment (sFactor z) l s +
        36*z*(1-z)*a.2*second (l a.1)*signedSum second l s := by
    induction s with
    | nil => simp [signedSum,moment]
    | cons p r ih =>
      simp only [moment,signedSum] at ih ⊢
      rw [List.map_cons,List.sum_cons, ih, List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      unfold elasticDist
      rw [kernel_var]
      ring
  induction r with
  | nil => simp [energy,signedSum,moment]
  | cons p t ih =>
    change (s.map fun b => p.2*b.2*(9-2*elasticDist z l p.1 b.1)).sum +
      energy (elasticDist z l) t s = _
    rw [hi,ih]
    simp only [moment,signedSum,List.map_cons,List.sum_cons]
    ring

theorem elastic_ok {z : ℝ} (ha : 2/3 ≤ z) (hb : z ≤ 3/4) (l : V → Hue) :
    Admissible (elasticDist z l) := by
  have hz : 0 ≤ z := by linarith
  have hl : 9*z ≤ 36*z*(1-z) := by nlinarith
  have hh : 36*z*(1-z) ≤ 18*z := by nlinarith
  have diag (i : Hue) : elastic z i i = 0 := by simp [elastic]
  have sym (i j : Hue) : elastic z i j = elastic z j i := by
    unfold elastic
    simp only [eq_comm,or_comm]
  have diff (i j : Hue) (h : i ≠ j) : 9*z ≤ elastic z i j ∧ elastic z i j ≤ 18*z := by
    rw [elastic,if_neg h]; split <;> constructor <;> linarith
  have pos (i j : Hue) : 0 ≤ elastic z i j := by
    by_cases h : i=j
    · rw [h,diag]
    · linarith [(diff i j h).1]
  constructor
  · intro i; exact diag _
  · intro i j; exact sym _ _
  · intro i j; exact pos _ _
  · intro i j k
    unfold elasticDist
    by_cases h : l i = l j
    · rw [h,diag,zero_add]
    by_cases h' : l j = l k
    · rw [h',diag,add_zero]
    by_cases h'' : l i = l k
    · rw [h'',diag]; exact add_nonneg (pos _ _) (pos _ _)
    linarith [(diff _ _ h).1,(diff _ _ h').1,(diff _ _ h'').2]
  · intro a b c d'
    unfold elasticDist
    have rep : ∀ i j k n : Hue, i=j ∨ k=n ∨ i=k ∨ i=n ∨ j=k ∨ j=n := by decide +kernel
    have hn (i j k n) := mul_nonneg (pos i j) (pos k n)
    rcases rep (l a) (l b) (l c) (l d') with h|h|h|h|h|h
    · rw [h,diag,zero_mul]; exact add_nonneg (hn _ _ _ _) (hn _ _ _ _)
    · rw [h,diag,mul_zero]; exact add_nonneg (hn _ _ _ _) (hn _ _ _ _)
    · rw [h,diag,zero_mul,zero_add,sym (l b) (l c),mul_comm]
    · rw [h,diag,zero_mul,add_zero,sym (l b) (l d'),sym (l c) (l d'),mul_comm]
    · rw [h,diag,mul_zero,add_zero]
    · rw [h,diag,mul_zero,zero_add,sym (l c) (l d')]
  · intro u _
    rw [energy_var]
    have hn : 0 ≤ 36*z*(1-z) := by linarith
    rw [mul_assoc 9,mul_assoc (36*z*(1-z))]
    exact add_nonneg (mul_nonneg (by norm_num) (mul_self_nonneg _))
      (mul_nonneg hn (mul_self_nonneg _))

def baseTags : Fin 2 → Tag := fun _ => 0
def perturbation (z : ℝ) := elasticDist z (paint baseTags)

theorem changed_sum (z : ℝ) (j : Fin 2) :
    perimeter (perturbation z) (arm j) = 8*(9*z)+6*(36*z*(1-z)) := by
  let term := fun p : Pair => elastic z (shade 0 p.1) (shade 0 p.2)
  have h : perimeter (perturbation z) (arm j) = (edges.map term).sum := by
    simp only [perimeter,perturbation,elasticDist,paint_arm,baseTags,term]
  rw [h]
  let x := 9*z
  let y := 36*z*(1-z)
  have hh : edges.map term = [x,x,y,x,x,y,x,y,x,x,y,x,0,y,y] := by rfl
  rw [hh]
  simp only [List.sum_cons,List.sum_nil,x,y]
  ring

theorem sharp_family (t : ℝ) (h : 0 < t) (hu : t ≤ 1/12) :
    let D := perturbation (2/3+t)
    Admissible D ∧ 64/3 - objective D = 48*t^2 ∧
    ∀ M : Dist Bridge, Admissible M → objective M = 64/3 →
      ∃ u v, t ≤ |D u v / 9 - M u v / 9| := by
  dsimp only
  refine ⟨elastic_ok (by linarith) (by linarith) _,?_,?_⟩
  · unfold objective
    simp only [changed_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
    push_cast
    ring
  · intro M hm he
    rw [← show optimum (Fin 2) = 64/3 by norm_num [optimum]] at he
    obtain ⟨c,rfl⟩ := rigid hm he
    refine ⟨arm 0 0,arm 0 2,?_⟩
    rw [dist_fits c 0]
    have he' : perturbation (2/3+t) (arm 0 0) (arm 0 2) = 9*(2/3+t) := by rfl
    rw [he']
    have ht : ∀ k : Tag, aim k 0 2 = 0 ∨ aim k 0 2 = 6 ∨ aim k 0 2 = 8 := by decide +kernel
    rcases ht (c 0) with ha|ha|ha <;> rw [ha] <;> push_cast
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

end Orchard
