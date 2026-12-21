import Local

/-! Scaled distance matrices on any set. The kernel 9-2D is tested on
all finite lists of nonnegative real masses. Labels may be repeated. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Orchard
variable {V : Type}

abbrev Dist (V : Type) := V → V → ℝ
abbrev Cloud (V : Type) := List (V × ℝ)

def energy (D : Dist V) (r s : Cloud V) : ℝ :=
  (r.map fun u => (s.map fun v => u.2*v.2*(9-2*D u.1 v.1)).sum).sum

structure Admissible (D : Dist V) : Prop where
  diag : ∀ i, D i i = 0
  symm : ∀ i j, D i j = D j i
  pos : ∀ i j, 0 ≤ D i j
  tri : ∀ i j k, D i k ≤ D i j + D j k
  pto : ∀ i j k l, D i j * D k l ≤ D i k * D j l + D i l * D j k
  cop : ∀ r : Cloud V, (∀ p ∈ r, 0 ≤ p.2) → 0 ≤ energy D r r

variable {D : Dist V}

theorem Admissible.upper (h : Admissible D) (a b : V) : D a b ≤ 9 := by
  have hh := h.cop [(a,1),(b,1)] (by simp)
  simp only [energy, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    h.diag,h.symm b a] at hh
  linarith

theorem Admissible.replace (h : Admissible D) {a b : V} (hz : D a b = 0)
    (c : V) : D a c = D b c := by
  have hh := h.tri b a c
  rw [h.symm b a,hz] at hh
  linarith [h.tri a b c]

def weights (f : Site → V) (r : List Site) (a : ℝ) : Cloud V :=
  r.map fun i => (f i,a)

theorem weights_nn (f : Site → V) (r : List Site) (a : ℝ) (ha : 0 ≤ a) :
    ∀ p ∈ weights f r a, 0 ≤ p.2 := by
  simp [weights,ha]

theorem energy_left (r s t : Cloud V) :
    energy D (r++s) t = energy D r t + energy D s t := by
  simp [energy]

theorem energy_right (r s t : Cloud V) :
    energy D r (s++t) = energy D r s + energy D r t := by
  simp [energy, List.sum_map_add]

theorem energy_concat (r s : Cloud V) :
    energy D (r++s) (r++s) = energy D r r + energy D r s + (energy D s r + energy D s s) := by
  rw [energy_left,energy_right,energy_right]

theorem sum_factor {α : Type} (l : List α) (a : ℝ) (f : α → ℝ) :
    (l.map fun i => a*f i).sum = a*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons i r ih => simp [ih, mul_add]

theorem energy_scale (D : Dist V) (f : Site → V) (r s : List Site) (a b : ℝ) :
    energy D (weights f r a) (weights f s b) =
      a*b*energy D (weights f r 1) (weights f s 1) := by
  simp only [energy,weights,List.map_map,Function.comp_def,one_mul]
  simp_rw [sum_factor]

theorem mass_polynomial (D : Dist V) (f : Site → V) (r s : List Site) (a b : ℝ) :
    energy D (weights f r a++weights f s b) (weights f r a++weights f s b) =
    mix (energy D (weights f r 1) (weights f r 1))
        (energy D (weights f s 1) (weights f s 1))
        (energy D (weights f (r++s) 1) (weights f (r++s) 1)) a b := by
  have hu : weights f (r++s) 1 = weights f r 1 ++ weights f s 1 := List.map_append
  rw [energy_concat, hu, energy_concat, energy_scale _ _ _ _ a a, energy_scale _ _ _ _ a b,
    energy_scale _ _ _ _ b a, energy_scale _ _ _ _ b b]
  unfold mix
  ring

noncomputable def chart (D : Dist V) (f : Site → V) (k : ℕ) : ℝ :=
  if k = 0 then 1 else D (f (decode k).1) (f (decode k).2)

theorem chart_d (h : Admissible D) (f : Site → V) (i j : Site) :
    d (chart D f) i j = D (f i) (f j) := by
  by_cases hij : i=j
  · subst j; rw [d_self,h.diag]
  have hi : slot i j ≠ 0 := by simp [slot]
  simp only [d,line,if_neg hij,eval,Int.cast_one,one_mul,add_zero,chart,if_neg hi]
  rcases decode_ok i j hij with he|he
  · rw [he]
  · rw [he]; exact h.symm _ _

theorem sum_minus {α : Type} (l : List α) (a b : ℝ) (f : α → ℝ) :
    (l.map fun i => a - b*f i).sum = a*l.length-b*(l.map f).sum := by
  induction l with
  | nil => simp
  | cons i r ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
    push_cast
    ring

theorem chart_test (h : Admissible D) (f : Site → V) (r : List Site) :
    test (chart D f) r = energy D (weights f r 1) (weights f r 1) := by
  rw [mass_eq _ (by simp [chart])]
  simp only [chart_d h,energy,weights,List.map_map,Function.comp_def,one_mul]
  simp_rw [sum_minus]

theorem chart_good (h : Admissible D) (f : Site → V) : Good (chart D f) := by
  constructor
  · simp [chart]
  · intro k
    unfold chart
    split
    · norm_num
    · exact ⟨h.pos _ _,h.upper _ _⟩
  · intros; simp only [chart_d h]; exact h.tri _ _ _
  · intros; simp only [chart_d h]; exact h.pto _ _ _ _
  · intro r s a b ha hb
    rw [chart_test h,chart_test h,chart_test h,← mass_polynomial]
    apply h.cop
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact weights_nn _ _ _ ha p h1
    · exact weights_nn _ _ _ hb p h2

def perimeter (D : Dist V) (f : Site → V) : ℝ :=
  (edges.map fun p => D (f p.1) (f p.2)).sum

def Fits (D : Dist V) (f : Site → V) (c : Tag) : Prop :=
  ∀ i j, D (f i) (f j) = (aim c i j : ℝ)

theorem half_bound (h : Admissible D) (f : Site → V) :
    perimeter D f ≤ 96 ∧ (perimeter D f = 96 ↔ ∃ c, Fits D f c) := by
  have h1 := half_iff _ (chart_good h f)
  rw [gap_eq (chart_good h f)] at h1
  simp only [chart_d h] at h1
  unfold perimeter
  refine ⟨by linarith [h1.1], ?_⟩
  rw [← eq_comm, ← sub_eq_zero]
  exact h1.2

end Orchard
