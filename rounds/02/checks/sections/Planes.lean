import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Card

/-! The core capacity, its dense case, self-duality, and projection splitting.
    The quadratic space is an arbitrary nondegenerate binary space. -/
namespace Orchard
open LinearMap Module
abbrev F := ZMod 2
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {B : LinearMap.BilinForm F V} {Q : V → F}

theorem sub_orth (Bsym : B.IsSymm) {S : Set V}
    (h : ∀ x ∈ S, ∀ y ∈ S, B x y = 0) :
    Submodule.span F S ≤ B.orthogonal (Submodule.span F S) := by
  rw [Submodule.span_le]
  intro x hx
  change x ∈ B.orthogonal (Submodule.span F S)
  apply BilinForm.mem_orthogonal_iff.mpr
  intro y hy
  unfold BilinForm.IsOrtho
  rw [Bsym.eq]
  have le : Submodule.span F S ≤ LinearMap.ker (B x) :=
    Submodule.span_le.mpr (fun z hz => LinearMap.mem_ker.mpr (h x hx z hz))
  exact LinearMap.mem_ker.mp (le hy)

/-- It suffices to assume that a translated compatible family lies on Q=0
    and all pairwise sums do too. -/
theorem span_singular (Bsym : B.IsSymm)
    (polar : ∀ x y, Q (x+y) = Q x + Q y + B x y)
    (qzero : Q 0 = 0) {S : Set V} (q : ∀ x ∈ S, Q x = 0)
    (pair : ∀ x ∈ S, ∀ y ∈ S, Q (x+y) = 0) :
    Submodule.span F S ≤ B.orthogonal (Submodule.span F S) ∧
    ∀ x ∈ Submodule.span F S, Q x = 0 := by
  have le : Submodule.span F S ≤ B.orthogonal (Submodule.span F S) := by
    apply sub_orth Bsym
    intro x hx y hy
    have a := pair x hx y hy
    rwa [polar, q x hx, q y hy, zero_add, zero_add] at a
  refine ⟨le, ?_⟩
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact q x hx
  | zero => exact qzero
  | add x y hx hy qx qy =>
    have oo := BilinForm.mem_orthogonal_iff.mp (le hy) x hx
    rw [polar, qx, qy, zero_add, zero_add]
    exact oo
  | smul a x hx qx =>
    have decide₂ : ∀ v : F, v = 0 ∨ v = 1 := by decide
    rcases decide₂ a with e|e
    · simp [e, qzero]
    · simp [e, qx]

variable [FiniteDimensional F V]

theorem ortho_dim (Bsym : B.IsSymm) (Bnd : B.Nondegenerate)
    (L : Submodule F V) :
    finrank F L + finrank F (B.orthogonal L) = finrank F V := by
  have eqn := BilinForm.finrank_add_finrank_orthogonal Bsym.isRefl L
  rw [BilinForm.orthogonal_top_eq_bot Bnd Bsym.isRefl, inf_bot_eq] at eqn
  simpa using eqn

theorem ortho_size (Bsym : B.IsSymm) (Bnd : B.Nondegenerate)
    (L : Submodule F V) :
    Nat.card L * Nat.card (B.orthogonal L) = Nat.card V := by
  rw [Module.natCard_eq_pow_finrank (K := F), Module.natCard_eq_pow_finrank (K := F)
    (V := ↥(B.orthogonal L)), ← pow_add, ortho_dim Bsym Bnd,
    Module.natCard_eq_pow_finrank (K := F) (V := V)]

theorem core_size (Bsym : B.IsSymm) (Bnd : B.Nondegenerate)
    (k : ℕ) (dim : finrank F V = 2*k) (L : Submodule F V)
    (iso : L ≤ B.orthogonal L) :
    Nat.card L ≤ 2^k ∧ (2^k < 2 * Nat.card L → L = B.orthogonal L) := by
  have eqn := ortho_dim Bsym Bnd L
  have hle := Submodule.finrank_mono iso
  have cardL : Nat.card L = 2^(finrank F L) := by
    rw [Module.natCard_eq_pow_finrank (K := F)]
    simp [F, Nat.card_eq_fintype_card, ZMod.card]
  rw [cardL]
  constructor
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro h
    apply Submodule.eq_of_le_of_finrank_le iso
    by_contra! lt
    have small : 2^(finrank F L+1) ≤ (2:ℕ)^k :=
      Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at small
    omega

theorem compatible_family [Finite V] (Bsym : B.IsSymm) (Bnd : B.Nondegenerate)
    (polar : ∀ x y, Q (x+y) = Q x + Q y + B x y)
    (qzero : Q 0 = 0) (k : ℕ) (dim : finrank F V = 2*k) (S : Finset V)
    (pair : ∀ x ∈ S, ∀ y ∈ S, Q (x+y) = 0) :
    S.card ≤ 2^k ∧ (2^k < 2 * S.card →
       ∃ b ∈ S, ∃ L : Submodule F V, L = B.orthogonal L ∧
         (∀ x ∈ L, Q x = 0) ∧ (∀ x ∈ S, x+b ∈ L)) := by
  classical
  obtain emp|⟨b,hb⟩ := S.eq_empty_or_nonempty
  · simp [emp]
  let T := (fun x => x+b) '' (↑S : Set V)
  have bb : b+b = 0 := by
    have hh := congrArg (fun a : F => a • b) (CharTwo.add_self_eq_zero (1:F))
    simpa only [add_smul, one_smul, zero_smul] using hh
  have hq : ∀ x ∈ T, Q x = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    exact pair x (Finset.mem_coe.mp hx) b hb
  have hp : ∀ x ∈ T, ∀ y ∈ T, Q (x+y) = 0 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [add_add_add_comm, bb, add_zero]
    exact pair x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)
  obtain ⟨le, sing⟩ := span_singular Bsym polar qzero hq hp
  let L := Submodule.span F T
  have contains : ∀ x ∈ S, x+b ∈ L :=
    fun x hx => Submodule.subset_span ⟨x, Finset.mem_coe.mpr hx, rfl⟩
  let incl : (↑S : Type _) → L := fun x => ⟨x.val+b,contains x.val x.property⟩
  have inj : Function.Injective incl := by
    intro x y e
    exact Subtype.ext (add_right_cancel (congrArg Subtype.val e))
  have cs : S.card ≤ Nat.card L := by
    simpa using Nat.card_le_card_of_injective incl inj
  obtain ⟨cap,dense⟩ := core_size Bsym Bnd k dim L le
  exact ⟨cs.trans cap, fun h => ⟨b,hb,L,dense (by omega),sing,contains⟩⟩

omit [FiniteDimensional F V] in
/-- A translated quadratic form constant on a self-dual singular plane
    must vanish on that plane. -/
theorem constant_iff_mem
    (polar : ∀ x y, Q (x+y) = Q x + Q y + B x y)
    (L : Submodule F V) (self : L = B.orthogonal L)
    (zero : ∀ x ∈ L, Q x = 0) (a : V) (c : F) :
    (∀ x ∈ L, Q (x+a) = c) ↔ (a ∈ L ∧ c = 0) := by
  constructor
  · intro h
    have val : Q a = c := by simpa using h 0 L.zero_mem
    have mem : a ∈ L := by
      rw [self]
      apply BilinForm.mem_orthogonal_iff.mpr
      intro x hx
      have e := h x hx
      rw [polar, zero x hx, zero_add, val] at e
      exact add_left_cancel (e.trans (add_zero c).symm)
    exact ⟨mem, val.symm.trans (zero a mem)⟩
  · rintro ⟨ha,rfl⟩ x hx
    exact zero _ (L.add_mem hx ha)

section Projection
variable {H R : Type*} [AddCommGroup H] [Module F H] [AddCommGroup R] [Module F R]
variable {C : LinearMap.BilinForm F (H × R)} {D : LinearMap.BilinForm F H}

/-- For a self-dual subspace, the perpendicular of a projection is the
    part of the original space supported on that factor. -/
theorem projection_perp (L : Submodule F (H × R)) (self : L = C.orthogonal L)
    (direct : ∀ x y, C x (y,0) = D x.1 y) (a : H) :
    a ∈ D.orthogonal (L.map (LinearMap.fst F H R)) ↔ (a,(0:R)) ∈ L := by
  conv_rhs => rw [self]
  rw [BilinForm.mem_orthogonal_iff, BilinForm.mem_orthogonal_iff]
  constructor
  · intro h x hx
    rw [BilinForm.isOrtho_def, direct]
    exact h x.1 (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hy
    have hh := h x hx
    rw [BilinForm.isOrtho_def, direct] at hh
    exact hh

theorem projection_split (L : Submodule F (H × R)) (self : L = C.orthogonal L)
    (direct : ∀ x y, C x (y,0) = D x.1 y)
    (iso : L.map (LinearMap.fst F H R) ≤ D.orthogonal (L.map (LinearMap.fst F H R))) :
    L = (L.map (LinearMap.fst F H R)).prod (L.map (LinearMap.snd F H R)) := by
  have horizontal : ∀ a ∈ L.map (LinearMap.fst F H R), (a,(0:R)) ∈ L :=
    fun a ha => (projection_perp L self direct a).mp (iso ha)
  apply le_antisymm
  · exact fun x hx => ⟨Submodule.mem_map.mpr ⟨x,hx,rfl⟩,Submodule.mem_map.mpr ⟨x,hx,rfl⟩⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := Submodule.mem_prod.mp h
    obtain ⟨⟨x,y⟩,hxy,e⟩ := Submodule.mem_map.mp hb
    change y = b at e
    subst y
    have hx := horizontal x (Submodule.mem_map.mpr ⟨(x,b),hxy,rfl⟩)
    have hv : ((0:H),b) ∈ L := by simpa using L.sub_mem hxy hx
    simpa using L.add_mem (horizontal a ha) hv
end Projection
end Orchard
