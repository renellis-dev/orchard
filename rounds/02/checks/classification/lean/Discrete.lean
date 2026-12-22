import Builders
import Mathlib.Logic.Equiv.Basic
namespace Orchard.Agreement
open Finset
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {u v i j : ι}

omit [Fintype ι] in
theorem pair_perm (h : u ≠ v) (t : i ≠ j) :
    ∃ f : Equiv.Perm ι, f u = i ∧ f v = j := by
  let g := Equiv.swap u i
  have l : g u = i := Equiv.swap_apply_left u i
  have hh : i ≠ g v := by rw [← l];exact g.injective.ne h
  refine ⟨g.trans (Equiv.swap (g v) j),?_,?_⟩
  · rw [Equiv.trans_apply,l,Equiv.swap_apply_of_ne_of_ne hh t]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left]

def fee (u v : ι) (E : 𝕜) (i : ι) : 𝕜 :=
  (if i=u then E else 0) + (if i=v then E else 0)

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem pricing (u v : ι) (E x : 𝕜) (p : ι → 𝕜) :
    (∑ i, (p i ^ 2 - (x - fee u v E i) * p i)) =
    (∑ i, p i ^ 2) + E*(p u+p v) - x*mass p := by
  have g (i : ι) : (p i ^ 2 - (x - fee u v E i) * p i) =
      p i ^ 2 + ((if i=u then E*p u else 0) + (if i=v then E*p v else 0)) - x*p i := by
    by_cases a : i=u
    · subst i
      by_cases b : u=v
      · subst v; simp [fee]; ring
      · simp [fee,b];ring
    · by_cases b : i=v
      · subst i;simp [fee,a];ring
      · simp [fee,a,b]
  simp_rw [g,sum_sub_distrib,sum_add_distrib]
  simp [mass,mul_add,mul_sum]

/-- Last chosen marginal increment ≤ x ≤ next unused increment for every class.
    This certifies a globally best integer diagonal, even against arbitrary
    (not necessarily integral) nonnegative off-diagonal tables. -/
theorem discrete_optimal [Nontrivial ι] (ne : u ≠ v) (y a : ι → ℕ)
    {q : ι → ι → 𝕜} {x : 𝕜}
    (h : ∀ i j, 0 ≤ q i j) (hz : ∀ i, q i i = 0)
    (same : mass (fun i => (y i : 𝕜)) = mass (fun i => (a i : 𝕜)))
    (lo : ∀ i, y i=0 ∨ 2*(y i : 𝕜)-1 ≤ x-fee u v (err q) i)
    (hi : ∀ i, x-fee u v (err q) i ≤ 2*(y i : 𝕜)+1) :
    dot (fun i => (y i : 𝕜)) (edge u v (err q)) ≤ dot (fun i => (a i : 𝕜)) q := by
  rw [edge_dot ne]
  refine dot_local h hz ?_
  intro i j hij
  obtain ⟨f,fu,fv⟩ := pair_perm ne hij
  let z (i : ι) := (a (f i) : 𝕜)
  let p (i : ι) := (y i : 𝕜)
  have single (i : ι) :
      p i ^ 2 - (x-fee u v (err q) i)*p i ≤
      z i ^ 2 - (x-fee u v (err q) i)*z i := by
    dsimp [p,z]
    linarith only [discrete (y i) (a (f i)) (lo i) (hi i)]
  have g := sum_le_sum (s:=univ) (fun i _ => single i)
  rw [pricing u v (err q) x p, pricing u v (err q) x z] at g
  have tot : mass z = mass p := by
    exact (Equiv.sum_comp f (fun t => (a t : 𝕜))).trans same.symm
  have sq : (∑ i, (z i)^2) = ∑ i, (a i : 𝕜)^2 := Equiv.sum_comp f (fun t => (a t:𝕜)^2)
  have l : z u = (a i:𝕜) := by simp [z,fu]
  have r : z v = (a j:𝕜) := by simp [z,fv]
  rw [tot,sq,l,r] at g
  exact (sub_le_sub_iff_right _).mp g

end Orchard.Agreement
