import Planes
namespace Orchard
open Finset LinearMap Module

theorem difference_realized {V : Type*} [AddCommGroup V] [Fintype V] (s : Finset V)
    (many : Fintype.card V < 2*s.card) (a : V) :
    ∃ x ∈ s, x+a ∈ s := by
  classical
  let e := (Equiv.addRight a).toEmbedding
  have hu := card_union_add_card_inter s (s.map e)
  have hb := card_le_univ (s ∪ s.map e)
  rw [card_map] at hu
  have pos : 0 < (s ∩ s.map e).card := by omega
  obtain ⟨y,hy⟩ := card_pos.mp pos
  obtain ⟨mem,fromMap⟩ := mem_inter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_map.mp fromMap
  exact ⟨x,hx,mem⟩

variable {R H : Type*} [AddCommGroup R] [Module F R] [AddCommGroup H] [Module F H]
variable {C : LinearMap.BilinForm F (R × H)} {D : LinearMap.BilinForm F R}

/-- Translated to the base point of L. The per-head function f is arbitrary.
    Every compatible word with a core tail has its tail in the projection. -/
theorem tail_mem [FiniteDimensional F R]
    (L : Submodule F (R × H)) [Fintype L]
    (self : L = C.orthogonal L)
    (direct : ∀ x y, C x (y,0) = D x.1 y)
    (ds : D.IsSymm) (dn : D.Nondegenerate)
    (Q : R → F) (polar : ∀ x y, Q (x+y) = Q x + Q y + D x y)
    (sing : ∀ y : R, (y, (0:H)) ∈ L → Q y = 0)
    (s : Finset L) (many : Fintype.card L < 2*s.card) (f : H → F) (w : R)
    (ok : ∀ x ∈ s, Q (x.val.1+w) = f x.val.2) :
    w ∈ L.map (LinearMap.fst F R H) := by
  let Y := L.map (LinearMap.fst F R H)
  change w ∈ Y
  rw [← BilinForm.orthogonal_orthogonal dn ds.isRefl Y]
  apply BilinForm.mem_orthogonal_iff.mpr
  intro u hu
  have pure := (projection_perp L self direct u).mp hu
  let a : L := ⟨(u,0),pure⟩
  obtain ⟨x,hx,hxa⟩ := difference_realized s many a
  have val := ok (x+a) hxa
  change Q (x.val.1 + u + w) = f (x.val.2 + 0) at val
  have proj : x.val.1 ∈ Y := Submodule.mem_map.mpr ⟨x.val,x.property,rfl⟩
  have zero : D x.val.1 u = 0 := BilinForm.mem_orthogonal_iff.mp hu _ proj
  rw [add_zero, ← ok x hx, add_right_comm, polar _ u, sing _ pure, add_zero,
      map_add, LinearMap.add_apply, zero, zero_add] at val
  rw [BilinForm.isOrtho_def, ds.eq]
  exact add_left_cancel (val.trans (add_zero _).symm)

/-- A projection of a self-dual subspace is coisotropic. Its radical is
    precisely the perpendicular, of codimension fixed by the projection. -/
theorem rank_formula [FiniteDimensional F R]
    (L : Submodule F (R × H)) (self : L = C.orthogonal L)
    (direct : ∀ x y, C x (y,0) = D x.1 y)
    (ds : D.IsSymm) (dn : D.Nondegenerate) :
    let Y := L.map (LinearMap.fst F R H)
    finrank F Y + finrank F (Y ⊓ D.orthogonal Y : Submodule F R) = finrank F R := by
  let Y := L.map (LinearMap.fst F R H)
  have coiso : D.orthogonal Y ≤ Y := by
    intro u hu
    have pure := (projection_perp L self direct u).mp hu
    exact Submodule.mem_map.mpr ⟨(u,0),pure,rfl⟩
  change finrank F Y + finrank F (Y ⊓ D.orthogonal Y : Submodule F R) = finrank F R
  rw [inf_eq_right.mpr coiso]
  exact ortho_dim ds dn Y
end Orchard
