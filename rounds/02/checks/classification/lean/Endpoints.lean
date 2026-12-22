import Table

namespace Orchard.Agreement
open Finset
variable {ι 𝕜 : Type*} [Fintype ι] [Nontrivial ι]
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {q : ι → ι → 𝕜} {d : ι → 𝕜}

/-- Everywhere valid. Sharp for errors ≤ 2*N/k. -/
theorem lower_few (h : ∀ i j, 0 ≤ q i j) (hz : ∀ i, q i i = 0)
    {t : 𝕜} (ht : (Fintype.card ι : 𝕜) * t = mass d + err q) :
    (Fintype.card ι : 𝕜) * t^2 - err q ^ 2 / 2 ≤ dot d q := by
  have H := dot_dual (d:=d) (L:=2*t) (A:=(t-err q/2)^2) (B:=t^2)
    h hz (fun i => by nlinarith only [sq_nonneg (d i-t)])
    (fun i => by nlinarith only [sq_nonneg (d i-(t-err q/2))])
  linarith only [H, congrArg (· * t) ht]

/-- The second branch when two labels may be devoted entirely to errors. -/
theorem lower_many (hd : ∀ i, 0 ≤ d i) (h : ∀ i j, 0 ≤ q i j) (hz : ∀ i, q i i = 0)
    {t : 𝕜} (ht : ((Fintype.card ι : 𝕜)-2) * t = mass d) (he : 2*t ≤ err q) :
    ((Fintype.card ι : 𝕜)-2) * t^2 ≤ dot d q := by
  have H := dot_dual (d:=d) (L:=2*t) (A:=0) (B:=t^2)
    h hz (fun i => by nlinarith only [sq_nonneg (d i-t)])
    (fun i => by nlinarith only [mul_le_mul_of_nonneg_right he (hd i),sq_nonneg (d i)])
  linarith only [H, congrArg (· * t) ht]

/-- Discrete support inequality. The price x need not be an integer. -/
theorem discrete (a n : ℕ) {x : 𝕜} (lo : a = 0 ∨ 2*(a:𝕜)-1 ≤ x)
    (hi : x ≤ 2*(a:𝕜)+1) :
    x * n - (a:𝕜) * (x - a) ≤ (n:𝕜)^2 := by
  rcases lt_trichotomy n a with l|eq|g
  · have h1 : (n:𝕜)+1 ≤ a := by exact_mod_cast (show n+1 ≤ a from l)
    have h2 := lo.resolve_left (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le n) l))
    have h3 : (n:𝕜)-a ≤ 0 := by linarith
    have h4 : (n:𝕜)+a-x ≤ 0 := by linarith
    linarith only [mul_nonneg_of_nonpos_of_nonpos h3 h4]
  · subst n; exact le_of_eq (by ring)
  · have h1 : (a:𝕜)+1 ≤ n := by exact_mod_cast (show a+1 ≤ n from g)
    have h3 : 0 ≤ (n:𝕜)-a := by linarith
    have h4 : 0 ≤ (n:𝕜)+a-x := by linarith
    linarith only [mul_nonneg h3 h4]

/-- Two labels pay the error price. Others do not. -/
theorem lower_integer (v : ι → ℕ) (h : ∀ i j, 0 ≤ q i j) (hz : ∀ i, q i i = 0)
    (a b : ℕ) {x : 𝕜}
    (al : a=0 ∨ 2*(a:𝕜)-1 ≤ x-err q) (ah : x-err q ≤ 2*(a:𝕜)+1)
    (bl : b=0 ∨ 2*(b:𝕜)-1 ≤ x) (bh : x ≤ 2*(b:𝕜)+1) :
    x*mass (fun i => (v i:𝕜)) - 2*((a:𝕜)*(x-err q-a)) -
      ((Fintype.card ι:𝕜)-2)*((b:𝕜)*(x-b)) ≤ dot (fun i => (v i:𝕜)) q :=
  dot_dual h hz (fun i => discrete b (v i) bl bh) (fun i => discrete a (v i) al ah)

end Orchard.Agreement
