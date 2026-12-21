import Algebra

/-! The local problem uses x = 9 d. All masses below are lists of sites,
with repetitions allowed. A and B may overlap in the two-level test. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Orchard

abbrev Site := Fin 8
abbrev Tag := Fin 10
abbrev Pair := Site × Site
abbrev Point := ℕ → ℝ

def sites : List Site := [0,1,2,3,4,5,6,7]
def pairs : List Pair := [(0,1),(0,2),(1,2),(0,3),(1,3),(2,3),(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(4,5),(0,6),(1,6),(2,6),(3,6),(4,6),(5,6),(0,7),(1,7),(2,7),(3,7),(4,7),(5,7),(6,7)]
def edges : List Pair := [(3,4),(3,5),(4,5),(2,4),(2,6),(4,6),(1,2),(1,5),(2,5),(0,3),(0,6),(3,6),(0,1),(0,7),(1,7)]

def slot (i j : Site) : ℕ :=
  let k := max i.val j.val
  (k*(k-1))/2 + min i.val j.val + 1

def one : Lin := [(0,1)]
def line (i j : Site) : Lin := if i = j then [] else [(slot i j,1)]
def d (x : Point) (i j : Site) : ℝ := eval x (line i j)
theorem to_d (x : Point) (i j : Site) : eval x (line i j) = d x i j := rfl

def walk (ls : List Pair) := ls.flatMap fun p => line p.1 p.2
def gap : Lin := scale 96 one ++ scale (-1) (walk edges)

def mass (r : List Site) : Lin :=
  [(0, ((9 * r.length * r.length : ℕ) : ℤ))] ++
  scale (-2) (r.flatMap fun i => r.flatMap fun j => line i j)

def test (x : Point) (r : List Site) := eval x (mass r)

def mix (u v w a b : ℝ) := a^2*u + b^2*v + a*b*(w-u-v)

/-- The required mass tests are the quadratic mass inequality on
a sum of two nonnegative multiples of counting measures. -/
structure Good (x : Point) : Prop where
  unit : x 0 = 1
  box : ∀ k, 0 ≤ x k ∧ x k ≤ 9
  tri : ∀ i j k, d x i k ≤ d x i j + d x j k
  pto : ∀ i j k l, d x i j*d x k l ≤ d x i k*d x j l + d x i l*d x j k
  cop : ∀ (r s : List Site) (a b : ℝ), 0 ≤ a → 0 ≤ b →
    0 ≤ mix (test x r) (test x s) (test x (r++s)) a b

theorem eval_one {x : Point} (h : Good x) : eval x one = 1 := by
  simp [one, eval, h.unit]

theorem d_self (x : Point) (i : Site) : d x i i = 0 := by simp [d,line,eval]

theorem d_symm (x : Point) (i j : Site) : d x i j = d x j i := by
  by_cases h : i = j
  · subst j; rfl
  simp [d, line, h, Ne.symm h, slot, max_comm, min_comm]

theorem d_box {x : Point} (h : Good x) (i j : Site) : 0 ≤ d x i j ∧ d x i j ≤ 9 := by
  by_cases hij : i=j
  · subst j; rw [d_self]; norm_num
  simpa [d, line, hij, eval] using h.box (slot i j)

theorem test_pos {x : Point} (h : Good x) (u : List Site) : 0 ≤ test x u := by
  simpa [mix] using h.cop u [] 1 0 (by norm_num) (by norm_num)

theorem test_three {x : Point} (h : Good x) (i j k : Site) :
    test x [i,j,k] = 81-4*(d x i j+d x i k+d x j k) := by
  simp only [test, mass, List.length_cons, List.length_nil, List.flatMap_cons,
    List.flatMap_nil, eval_add, eval_scale, eval, h.unit]
  change _ = 81 - 4*(eval x (line i j) + eval x (line i k) + eval x (line j k))
  simp only [to_d]
  rw [d_self, d_self, d_self, d_symm x j i, d_symm x k i, d_symm x k j]
  norm_num
  ring

/-- A root-free version of Bronder's split inequality (Lemma 4.1).
The polynomial identity uses a single explicitly chosen nonnegative mixture. -/
theorem split_pos {x : Point} (h : Good x) (r s : List Site) :
    0 ≤ 2*(test x r+test x s)*test x (r++s) - (test x r-test x s)^2 := by
  let u := test x r
  let v := test x s
  let w := test x (r++s)
  have hu : 0 ≤ u := test_pos h _
  have hv : 0 ≤ v := test_pos h _
  have hw : 0 ≤ w := test_pos h _
  change 0 ≤ 2*(u+v)*w - (u-v)^2
  rcases (add_nonneg hu hv).eq_or_lt with hs | hs
  · have h1 : u = 0 := by linarith
    have h2 : v = 0 := by linarith
    simp [h1,h2]
  have hm : 0 ≤ mix u v w (u+3*v) (3*u+v) := h.cop _ _ _ _ (by linarith) (by linarith)
  apply nonneg_of_mul_nonneg_right _ (show 0 < 2*(u+v) by linarith)
  calc
    0 ≤ mix u v w (u+3*v) (3*u+v) + (u-v)^2*w := add_nonneg hm (by positivity)
    _ = _ := by unfold mix; ring

def colors : Tag → List ℕ
  | 0 => [0,0,1,1,0,2,2,2]
  | 1 => [0,0,2,2,0,1,1,2]
  | 2 => [0,1,0,0,1,2,2,2]
  | 3 => [0,1,0,1,0,2,2,2]
  | 4 => [0,1,2,2,0,0,1,2]
  | 5 => [0,1,2,2,1,0,0,2]
  | 6 => [1,0,0,0,1,2,2,2]
  | 7 => [1,0,1,0,0,2,2,2]
  | 8 => [1,0,2,2,0,1,0,2]
  | 9 => [1,0,2,2,1,0,0,2]

def aim (c : Tag) (i j : Site) : ℕ :=
  let a := (colors c).getD i.val 0
  let b := (colors c).getD j.val 0
  if a = b then 0 else if a = 1 ∨ b = 1 then 6 else 8

def score (c : Tag) : Lin :=
  pairs.flatMap fun p => scale (2*(aim c p.1 p.2:ℤ)) (line p.1 p.2)

def Best (x : Point) (c : Tag) := ∀ j, eval x (score j) ≤ eval x (score c)
def deviations (c : Tag) : List Lin :=
  pairs.map fun p => line p.1 p.2 ++ [(0, -(aim c p.1 p.2:ℤ))]

def norm2 (x : Point) (c : Tag) := ((deviations c).map fun a => (eval x a)^2).sum

inductive Aff where
  | d0 (i j : Site)
  | u (i j : Site)
  | t (i j k : Site)
  | e (i j k : Site)
  | m (s : List Site)
  | v (j : Tag)

def Aff.lin (c : Tag) : Aff → Lin
  | .d0 i j => line i j
  | .u i j => scale 9 one ++ scale (-1) (line i j)
  | .t i j k => line i j ++ line j k ++ scale (-1) (line i k)
  | .e i j k => scale 81 one ++
      scale (-4) (line i j ++ line i k ++ line j k)
  | .m s => mass s
  | .v j => score c ++ scale (-1) (score j)

theorem Aff.pos {x : Point} {c : Tag} (hx : Good x) (hc : Best x c)
    (l : Aff) : 0 ≤ eval x (l.lin c) := by
  cases l with
  | d0 i j => exact (d_box hx i j).1
  | u i j =>
    simp only [Aff.lin, eval_add, eval_scale, eval_one hx, to_d]
    push_cast
    linarith [(d_box hx i j).2]
  | t i j k =>
    simp only [Aff.lin, eval_add, eval_scale, to_d]
    push_cast
    linarith [hx.tri i j k]
  | e i j k =>
    have h := test_pos hx [i,j,k]
    rw [test_three hx] at h
    simp only [Aff.lin, eval_add, eval_scale, eval_one hx, to_d]
    push_cast
    linarith
  | m s => exact test_pos hx s
  | v j =>
    simp only [Aff.lin, eval_add, eval_scale]
    push_cast
    linarith [hc j]

inductive Row where
  | both (l r : Aff)
  | p (i j k l : Site)
  | q (s : List Site)
  | split (r s : List Site)

def Row.poly (c : Tag) (w : ℤ) : Row → Quad
  | .both a b => [(w,a.lin c,b.lin c)]
  | .p i j k l => [(w,line i k,line j l),(w,line i l,line j k),(-w,line i j,line k l)]
  | .q u => [(w,mass u,one)]
  | .split r s =>
    let t := mass r ++ scale (-1) (mass s)
    [(2*w,mass r ++ mass s,mass (r++s)),(-w,t,t)]

def Row.real (x : Point) (c : Tag) : Row → ℝ
  | .both a b => eval x (a.lin c) * eval x (b.lin c)
  | .p i j k l => d x i k*d x j l+d x i l*d x j k-d x i j*d x k l
  | .q s => test x s
  | .split r s => 2*(test x r+test x s)*test x (r++s) - (test x r-test x s)^2

theorem Row.pos {x : Point} {c : Tag} (hx : Good x) (hc : Best x c)
    (l : Row) : 0 ≤ l.real x c := by
  cases l with
  | both a b => exact mul_nonneg (a.pos hx hc) (b.pos hx hc)
  | p i j k l => exact sub_nonneg.mpr (hx.pto i j k l)
  | q s => exact test_pos hx s
  | split r s => exact split_pos hx r s

theorem Row.eval_poly {x : Point} (hx : Good x) (c : Tag) (w : ℤ) (r : Row) :
    value x (r.poly c w) = (w:ℝ) * r.real x c := by
  cases r <;> simp only [Row.poly, Row.real, value, eval_add, eval_scale,
    eval_one hx, test, d] <;> push_cast <;> ring

end Orchard
