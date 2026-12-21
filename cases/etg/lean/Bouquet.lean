import Gluing
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! One copy for each j. The port is shared and all other sites are distinct.
Fin 2 is the line graph of the cubic bridge. All distances D are scaled by 9.
The objective below divides by 9, so the reported maximum is unscaled. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
namespace Orchard

abbrev Bouquet (J : Type) := Option (J × Fin 7)
variable {J : Type}

def arm (j : J) (i : Site) : Bouquet J :=
  if h : i.val < 7 then some (j,⟨i.val,h⟩) else none

theorem arm_port (j : J) : arm j 7 = none := by unfold arm; rw [dif_neg (by decide)]

theorem arm_covers [Nonempty J] (v : Bouquet J) : ∃ j i, v = arm j i := by
  rcases v with _ | ⟨j,i⟩
  · obtain ⟨k⟩ := ‹Nonempty J›
    exact ⟨k,7,(arm_port k).symm⟩
  · refine ⟨j,⟨i.val,by omega⟩,?_⟩
    simp [arm,i.isLt]

def paint (c : J → Tag) : Bouquet J → Hue
  | none => 2
  | some (j,i) => shade (c j) ⟨i.val,by omega⟩

theorem paint_arm (c : J → Tag) (j : J) (i : Site) :
    paint c (arm j i) = shade (c j) i := by
  unfold arm
  split
  · rfl
  · have hi : i = 7 := Fin.ext (by change i.val = 7; omega)
    rw [hi,shade_port]; rfl

def distOf (c : J → Tag) : Dist (Bouquet J) := model (paint c)

theorem dist_fits (c : J → Tag) (j : J) : Fits (distOf c) (arm j) (c j) := by
  intro i k
  simp only [distOf,model,paint_arm,aim_formula]

theorem templates_injective : ∀ i j : Tag, (∀ a b, aim i a b = aim j a b) → i = j :=
  by decide +kernel

theorem dist_injective : Function.Injective (distOf (J:=J)) := by
  intro c k h
  funext j
  apply templates_injective
  intro a b
  have h1 := dist_fits c j a b
  rw [h,dist_fits k j] at h1
  exact Nat.cast_injective (R:=ℝ) h1.symm

variable [Fintype J]

noncomputable def objective (D : Dist (Bouquet J)) : ℝ := (∑ j : J, perimeter D (arm j)) / 9
noncomputable def optimum (J : Type) [Fintype J] : ℝ := 32*(Fintype.card J:ℝ)/3

theorem bouquet_bound {D : Dist (Bouquet J)} (h : Admissible D) :
    objective D ≤ optimum J ∧
    (objective D = optimum J ↔ ∀ j, perimeter D (arm j) = 96) := by
  have hu : ∀ j ∈ (Finset.univ : Finset J), perimeter D (arm j) ≤ (96:ℝ) :=
    fun j _ => (half_bound h _).1
  have hl := Finset.sum_le_sum hu
  have he := Finset.sum_eq_sum_iff_of_le hu
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hl he
  simp only [Finset.mem_univ,forall_const] at he
  unfold objective optimum
  refine ⟨by linarith, ?_⟩
  rw [← he]
  constructor <;> intro hh <;> linarith

theorem attained (c : J → Tag) :
    Admissible (distOf c) ∧ objective (distOf c) = optimum J := by
  have h := model_admissible (paint c)
  refine ⟨h,(bouquet_bound h).2.mpr ?_⟩
  intro j
  exact (half_bound h _).2.mpr ⟨c j,dist_fits c j⟩

theorem rigid [Nonempty J] {D : Dist (Bouquet J)} (h : Admissible D)
    (he : objective D = optimum J) : ∃ c : J → Tag, D = distOf c := by
  have hc : ∀ j, ∃ c, Fits D (arm j) c :=
    fun j => (half_bound h _).2.mp ((bouquet_bound h).2.mp he j)
  choose c hfit using hc
  refine ⟨c,?_⟩
  funext a b
  obtain ⟨j,i,rfl⟩ := arm_covers a
  obtain ⟨k,t,rfl⟩ := arm_covers b
  rw [glued h (hfit j) (hfit k) (by rw [arm_port,arm_port])]
  simp only [distOf,model,paint_arm]

def Winners (J : Type) [Fintype J] := {D : Dist (Bouquet J) // Admissible D ∧ objective D = optimum J}

def toWinner (c : J → Tag) : Winners J := ⟨distOf c,attained c⟩

theorem winner_count (J : Type) [Fintype J] [Nonempty J] :
    Nat.card (Winners J) = 10 ^ Fintype.card J := by
  have hb : Function.Bijective (toWinner (J:=J)) := by
    constructor
    · intro c k h
      exact dist_injective (congrArg (fun w : Winners J => w.val) h)
    · rintro ⟨D,h,he⟩
      obtain ⟨c,rfl⟩ := rigid h he
      exact ⟨c,rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb),Nat.card_fun,
      Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  simp [Tag]

abbrev Bridge := Bouquet (Fin 2)

theorem bridge_bound (D : Dist Bridge) (h : Admissible D) : objective D ≤ 64/3 := by
  have ht : optimum (Fin 2) = 64/3 := by norm_num [optimum]
  rw [← ht]
  exact (bouquet_bound h).1

theorem bridge_optima :
    Nat.card {D : Dist Bridge // Admissible D ∧ objective D = 64/3} = 100 := by
  have ht : optimum (Fin 2) = 64/3 := by norm_num [optimum]
  rw [← ht]
  change Nat.card (Winners (Fin 2)) = 100
  rw [winner_count,Fintype.card_fin]
  norm_num

theorem bridge_sharp : ∃ D : Dist Bridge, Admissible D ∧ objective D = 64/3 := by
  have ht : optimum (Fin 2) = 64/3 := by norm_num [optimum]
  rw [← ht]
  exact ⟨_,attained (fun _ => 0)⟩

end Orchard
