import Planes
import Count

/-! Rank transfer, same-head fibers and a numerical estimate for sparse groups. -/
namespace Orchard
open LinearMap Module Finset

variable {I R H : Type*} [AddCommGroup R] [Module F R] [AddCommGroup H] [Module F H]
variable {D : LinearMap.BilinForm F R} {B : LinearMap.BilinForm F H}

theorem centered_pair (Q : R → F)
    (polar : ∀ x y, Q (x+y) = Q x + Q y + D x y)
    (r : I → R) (t : I → H) (compat : ∀ i j, B (t i) (t j) = Q (r i + r j))
    (a i j : I) :
    D (r i + r a) (r j + r a) = B (t i + t a) (t j + t a) := by
  have aa : r a + r a = 0 := by
    have h := congrArg (fun d : F => d • r a) (CharTwo.add_self_eq_zero (1:F))
    simpa only [add_smul, one_smul, zero_smul] using h
  have q0 : Q 0 = 0 := by
    have h := polar 0 0
    simp at h
    exact h
  have h := polar (r i + r a) (r j + r a)
  rw [add_add_add_comm, aa, add_zero] at h
  rw [map_add B, LinearMap.add_apply, map_add (B (t i)), map_add (B (t a)),
      compat, compat, compat, compat, aa, q0, add_zero, add_comm (r a) (r j), h]
  generalize Q (r i + r a) = x
  generalize Q (r j + r a) = y
  generalize D (r i + r a) (r j + r a) = z
  have all : ∀ x y z : F, z = (x + y + z + x) + y := by decide
  exact all x y z

def diffSpan (a : I) (r : I → R) :=
  Submodule.span F (Set.range (fun i => r i + r a))

theorem same_head (r : I → R) (t : I → H) (a i j : I) (e : t i = t j)
    (pairs : ∀ k l, D (r k + r a) (r l + r a) = B (t k + t a) (t l + t a)) :
    (r i + r a) - (r j + r a) ∈
      diffSpan a r ⊓ D.orthogonal (diffSpan a r) := by
  have mem : ∀ z, r z + r a ∈ diffSpan a r :=
    fun z => Submodule.subset_span ⟨z,rfl⟩
  let d := (r i + r a) - (r j + r a)
  have le : diffSpan a r ≤ LinearMap.ker ((LinearMap.flip D) d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change D (r l + r a) ((r i + r a) - (r j + r a)) = 0
    rw [map_sub,pairs,pairs,e,sub_self]
  exact ⟨Submodule.sub_mem _ (mem _) (mem _), BilinForm.mem_orthogonal_iff.mpr
    (fun x hx => LinearMap.mem_ker.mp (le hx))⟩

theorem radical_bound [Finite R]
    (W : Submodule F R) (r : I → W) (k : ℕ) (pick : Fin k → I)
    (indep : ∀ a : Fin k → F,
      (∀ j : I, ∑ i, a i * D (r j).val (r (pick i)).val = 0) → ∀ i, a i = 0) :
    2^k * Nat.card ↥(W ⊓ D.orthogonal W : Submodule F R) ≤ Nat.card W := by
  let K := W ⊓ D.orthogonal W
  let incl : K → W := fun z => ⟨z.val,z.property.1⟩
  let e : ((Fin k → F) × K) → W :=
    fun x => (∑ i, x.1 i • r (pick i)) + incl x.2
  have ev (x : ((Fin k → F) × K)) (j : I) :
      D (r j).val (e x).val = ∑ i, x.1 i * D (r j).val (r (pick i)).val := by
    have zz : D (r j).val (incl x.2).val = 0 :=
      BilinForm.mem_orthogonal_iff.mp x.2.property.2 _ (r j).property
    simp only [e, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      map_add, zz, add_zero, map_sum, map_smul, smul_eq_mul]
  have hinj : Function.Injective e := by
    rintro ⟨a,x⟩ ⟨b,y⟩ eqn
    have eq : a = b := by
      have zero := indep (fun i => a i - b i) (by
        intro j
        simp only [sub_mul, sum_sub_distrib]
        exact sub_eq_zero.mpr ((ev (a,x) j).symm.trans (by rw [eqn, ev])))
      exact funext fun i => sub_eq_zero.mp (zero i)
    subst b
    have sub : incl x = incl y := add_left_cancel eqn
    have same : x = y := Subtype.ext (congrArg (fun z : W => z.val) sub)
    exact Prod.ext rfl same
  have cap := Nat.card_le_card_of_injective e hinj
  rw [Nat.card_prod,Nat.card_fun] at cap
  have ff : Nat.card F = 2 := by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2
  have fk : Nat.card (Fin k) = k := by simp
  rw [ff,fk] at cap
  exact cap
end Orchard
