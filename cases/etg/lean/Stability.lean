import Quantitative
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Orchard
variable {V : Type} {D : Dist V}

private theorem first_err {R a b c d e f g : ℝ} (hr : 0 < R)
    (hs : a^2+b^2+c^2+d^2+e^2+f^2+g^2 ≤ 576*R^2) :
    a+b+c+d+e+f+3*g ≤ 93*R := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [hs, sq_nonneg (a-6*R),sq_nonneg (b-6*R),
    sq_nonneg (c-6*R),sq_nonneg (d-6*R),sq_nonneg (e-6*R),
    sq_nonneg (f-6*R),sq_nonneg (g-18*R)]

private theorem second_err {R a b c d e f g : ℝ} (hr : 0 < R)
    (hs : a^2+b^2+c^2+d^2+e^2+f^2+g^2 ≤ 576*R^2) :
    a+b+c+d+e+3*f+3*g ≤ 116*R := by
  apply le_of_mul_le_mul_left _ hr
  linarith only [hs,sq_nonneg R, sq_nonneg (a-5*R),sq_nonneg (b-5*R),
    sq_nonneg (c-5*R),sq_nonneg (d-5*R),sq_nonneg (e-5*R),
    sq_nonneg (f-15*R),sq_nonneg (g-15*R)]

private theorem align_A (h : Admissible D) (F G : Site → V) {R : ℝ}
    (hr : 0 < R) (hp : F 7 = G 7)
    (hs : restricted D F takeA + restricted D G farA ≤ 576*R^2)
    (ht : sumTo D F (G 0) ≤ 36+3*R) :
    D (F 0) (G 0) ≤ 96*R := by
  have h1 : (D (F 0) (F 1))^2+(D (F 0) (F 2))^2+
      (6-D (F 0) (F 3))^2+(6-D (F 0) (F 4))^2+
      (D (F 7) (F 5))^2+(D (F 7) (F 6))^2+(8-D (G 7) (G 0))^2 ≤ 576*R^2 := by
    simp only [restricted, takeA, farA, List.map_cons, List.map_nil,List.sum_cons,
      List.sum_nil] at hs
    change ((D (F 0) (F 1)-(↑(0:ℕ):ℝ))^2 + ((D (F 0) (F 2)-(↑(0:ℕ):ℝ))^2 +
      ((D (F 0) (F 3)-(↑(6:ℕ):ℝ))^2 + ((D (F 0) (F 4)-(↑(6:ℕ):ℝ))^2 +
      ((D (F 7) (F 5)-(↑(0:ℕ):ℝ))^2+((D (F 7) (F 6)-(↑(0:ℕ):ℝ))^2+0))))))+
      ((D (G 7) (G 0)-(↑(8:ℕ):ℝ))^2+0) ≤ _ at hs
    push_cast at hs
    linarith only [hs]
  have hc := first_err hr h1
  rw [←hp] at hc
  simp only [sumTo,sites,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ht
  linarith only [hc,ht,h.tri (F 0) (F 1) (G 0),h.tri (F 0) (F 2) (G 0),
    h.tri (F 0) (G 0) (F 3),h.symm (F 3) (G 0),
    h.tri (F 0) (G 0) (F 4),h.symm (F 4) (G 0),
    h.tri (F 7) (F 5) (G 0), h.tri (F 7) (F 6) (G 0)]

private theorem align_B (h : Admissible D) (F G : Site → V) {R : ℝ}
    (hr : 0 < R) (hp : F 7 = G 7)
    (hs : restricted D F takeB + restricted D G farB ≤ 576*R^2)
    (ht : sumTo D F (G 3) ≤ 36+3*R) (hu : D (F 0) (G 0) ≤ 96*R) :
    D (F 3) (G 3) ≤ 204*R := by
  have h1 : (D (F 0) (F 1))^2+(D (F 0) (F 2))^2+(D (F 3) (F 4))^2+
      (D (F 7) (F 5))^2+(D (F 7) (F 6))^2+
      (6-D (G 0) (G 3))^2+(6-D (G 7) (G 3))^2 ≤ 576*R^2 := by
    simp only [restricted,takeB,farB,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil] at hs
    change ((D (F 0) (F 1)-(↑(0:ℕ):ℝ))^2 + ((D (F 0) (F 2)-(↑(0:ℕ):ℝ))^2 +
      ((D (F 3) (F 4)-(↑(0:ℕ):ℝ))^2+((D (F 7) (F 5)-(↑(0:ℕ):ℝ))^2 +
      ((D (F 7) (F 6)-(↑(0:ℕ):ℝ))^2+0)))))+
      ((D (G 0) (G 3)-(↑(6:ℕ):ℝ))^2+((D (G 7) (G 3)-(↑(6:ℕ):ℝ))^2+0)) ≤ _ at hs
    push_cast at hs
    linarith only [hs]
  have hc := second_err hr h1
  rw [←hp] at hc
  simp only [sumTo,sites,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ht
  linarith only [hr,hc,ht,hu,h.tri (G 0) (F 0) (G 3), h.symm (G 0) (F 0),
    h.tri (F 0) (F 1) (G 3), h.tri (F 0) (F 2) (G 3),
    h.tri (F 3) (F 4) (G 3), h.tri (F 7) (F 5) (G 3),h.tri (F 7) (F 6) (G 3)]

theorem stable_pair (h : Admissible D) {f g : Site → V} {c k : Tag}
    (hf : Radii D f c) (hg : Radii D g k) (hp : f 7 = g 7)
    {R : ℝ} (hr : 0 < R) (hh : partLoss D f + partLoss D g ≤ R^2)
    (i j : Site) : |D (f i) (g j) - side (shade c i) (shade k j)| ≤ 256*R := by
  have h1 : partLoss D f ≤ R^2 := by linarith [loss_pos h g]
  have h2 : partLoss D g ≤ R^2 := by linarith [loss_pos h f]
  let F := f ∘ atSite c
  let G := g ∘ atSite k
  have hp' : F 7 = G 7 := by simp [F,G,at7,hp]
  obtain ⟨hca,hcb,_,_⟩ := four_subsets c
  obtain ⟨_,_,hka,hkb⟩ := four_subsets k
  have ha : D (F 0) (G 0) ≤ 96*R := align_A h F G hr hp'
    (by unfold F G; linarith only [subset_bound h hf _ hca,subset_bound h hg _ hka,hh])
    (contact_near h hf hr h1 _)
  have hb : D (F 3) (G 3) ≤ 204*R := align_B h F G hr hp'
    (by unfold F G; linarith only [subset_bound h hf _ hcb,subset_bound h hg _ hkb,hh])
    (contact_near h hf hr h1 _) ha
  have hab (t : Hue) : D (f (rep c t)) (g (rep k t)) ≤ 204*R := by
    simp only [F,G,Function.comp_apply,at0,at3] at ha hb
    have tr : ∀ a : Hue, a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel
    rcases tr t with rfl|rfl|rfl
    · linarith only [ha,hr]
    · exact hb
    · rw [rep_port,rep_port,hp,h.diag]; positivity
  have hi := individual h hf hr h1 i (rep c (shade k j))
  rw [aim_formula,rep_shade,abs_le] at hi
  have hj := individual h hg hr h2 (rep k (shade k j)) j
  rw [aim_formula,rep_shade] at hj
  simp only [side,if_true,Nat.cast_zero,sub_zero, abs_of_nonneg (h.pos _ _)] at hj
  let A := f (rep c (shade k j))
  let B := g (rep k (shade k j))
  have ht : D A (g j) ≤ 228*R := by
    linarith only [h.tri A B (g j),hab (shade k j),hj]
  rw [abs_le]
  constructor <;> linarith only [hi.1,hi.2,ht,h.symm A (g j),h.tri (f i) A (g j),
    h.tri (f i) (g j) A,hr]


/-- One common maximizing matrix works for all pairs, including those
belonging to different copies. The statement is uniform in their number.
The input and output distances here are expressed in the unscaled units. -/
theorem uniform_stability {J : Type} [Fintype J] [Nonempty J] {D : Dist (Bouquet J)}
    (h : Admissible D) {r : ℝ} (hr : 0 ≤ r)
    (hs : optimum J - objective D ≤ r^2) :
    ∃ c : J → Tag, ∀ u v, |D u v / 9 - distOf c u v / 9| ≤ 256*r := by
  classical
  rcases hr.eq_or_lt with he|he
  · have ee : objective D = optimum J := by
      rw [←he] at hs
      linarith [(bouquet_bound h).1]
    obtain ⟨c,hh⟩ := rigid h ee
    exact ⟨c,by simp [hh,←he]⟩
  have hw (j : J) : ∃ c, Radii D (arm j) c := by
    obtain ⟨c,_,ht⟩ := local_estimate _ (chart_good h (arm j))
    exact ⟨c,ht⟩
  choose c hc using hw
  have hp : 0 < 9*r := by positivity
  let L := fun j : J => partLoss D (arm j)
  have hn (j) : 0 ≤ L j := loss_pos h _
  have ht : ∑ j, L j ≤ (9*r)^2 := by
    simp only [L,partLoss,← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    unfold optimum objective at hs
    linarith only [hs]
  refine ⟨c,?_⟩
  intro u v
  obtain ⟨j,i,rfl⟩ := arm_covers u
  obtain ⟨k,t,rfl⟩ := arm_covers v
  rw [← sub_div,abs_div,abs_of_pos (show (0:ℝ)<9 by norm_num)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<9)).mpr
  simp only [distOf,model,paint_arm]
  by_cases heq : j=k
  · subst k
    have hu : L j ≤ (9*r)^2 := (Finset.single_le_sum
      (f:=L) (fun a _ => hn a) (Finset.mem_univ j)).trans ht
    have h1 := individual h (hc j) hp hu i t
    rw [aim_formula] at h1
    linarith only [h1,he]
  · have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f:=L)
      (Finset.subset_univ ({j,k} : Finset J)) (fun a _ _ => hn a)
    rw [Finset.sum_pair heq] at h2
    have hb := stable_pair h (hc j) (hc k) (by rw [arm_port,arm_port]) hp (h2.trans ht) i t
    linarith only [hb]

end Orchard
