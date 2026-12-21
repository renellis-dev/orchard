import Geometry

/-! A certificate proves an exact identity. Every summand on the right
is nonnegative and the multiplier on the left is strictly positive. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Orchard

def ceiling : Lin → ℕ
  | [] => 0
  | (i,v)::r => (if i = 0 then 1 else 9)*v.toNat + ceiling r

theorem ceiling_spec {x : Point} (h : Good x) (a : Lin) : eval x a ≤ ceiling a := by
  induction a with
  | nil => simp [eval, ceiling]
  | cons t r ih =>
    rcases t with ⟨i,v⟩
    rw [eval, ceiling, Nat.cast_add, Nat.cast_mul]
    apply add_le_add _ ih
    have hv : (v:ℝ) ≤ (v.toNat:ℝ) := by
      exact_mod_cast (show v ≤ (v.toNat:ℤ) by omega)
    have hi : x i ≤ ((if i=0 then 1 else 9 : ℕ) : ℝ) := by
      by_cases hz : i=0
      · simp [hz, h.unit]
      · simpa [hz] using (h.box i).2
    rw [mul_comm _ (↑v.toNat : ℝ)]
    exact mul_le_mul hv hi (h.box i).1 (by positivity)

def multiplier (c : Tag) : List (ℕ × Aff) → Lin
  | [] => []
  | (k,a)::r => scale k (a.lin c) ++ multiplier c r

theorem multiplier_pos {x : Point} {c : Tag} (h : Good x) (hc : Best x c)
    (l : List (ℕ × Aff)) : 0 ≤ eval x (multiplier c l) := by
  induction l with
  | nil => simp [multiplier,eval]
  | cons p t ih =>
    rcases p with ⟨k,a⟩
    rw [multiplier, eval_add, eval_scale, Int.cast_natCast]
    exact add_nonneg (mul_nonneg (by positivity) (a.pos h hc)) ih

def charge (x : Point) (c : Tag) : List (ℕ × Row) → ℝ
  | [] => 0
  | (k,a)::r => k*a.real x c + charge x c r

def rows (c : Tag) : List (ℕ × Row) → Quad
  | [] => []
  | (k,a)::r => a.poly c (-10368*k) ++ rows c r

theorem rows_eval {x : Point} (h : Good x) (c : Tag) (l : List (ℕ × Row)) :
    value x (rows c l) = -10368 * charge x c l := by
  induction l with
  | nil => simp [rows, value, charge]
  | cons p t ih =>
    rcases p with ⟨k,a⟩
    rw [rows, val_add, Row.eval_poly h, ih, charge]
    push_cast
    ring

theorem charge_pos {x : Point} {c : Tag} (h : Good x) (hc : Best x c)
    (l : List (ℕ × Row)) : 0 ≤ charge x c l := by
  induction l with
  | nil => simp [charge]
  | cons p t ih =>
    rcases p with ⟨k,a⟩
    rw [charge]
    exact add_nonneg (mul_nonneg (by positivity) (a.pos h hc)) ih

def leftover (l : List (ℕ × Lin)) : Quad := l.map fun p => (-(p.1:ℤ), p.2, p.2)

theorem leftover_neg (x : Point) (l : List (ℕ × Lin)) : value x (leftover l) ≤ 0 := by
  induction l with
  | nil => simp [leftover,value]
  | cons p r ih =>
    rcases p with ⟨k,a⟩
    change value x ((-(k:ℤ),a,a)::leftover r) ≤ 0
    rw [value, Int.cast_neg, Int.cast_natCast, mul_assoc]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (by simp) (mul_self_nonneg _)) ih

def distanceRows (u : ℕ) (l : List Lin) : Quad :=
  l.map fun a => (-2*(u:ℤ),a,a)

theorem distance_eval (x : Point) (u : ℕ) (l : List Lin) :
    value x (distanceRows u l) = -2*u*(l.map fun a => (eval x a)^2).sum := by
  induction l with
  | nil => simp [distanceRows,value]
  | cons a r ih =>
    change value x ((-2*(u:ℤ),a,a)::distanceRows u r) = _
    rw [value, ih, List.map_cons, List.sum_cons]
    push_cast
    ring

structure ProofData where
  base : ℕ
  mu : ℕ
  cap : ℕ
  extra : List (ℕ × Aff)
  terms : List (ℕ × Row)
  squares : List (ℕ × Lin)

def ProofData.denom (p : ProofData) (c : Tag) : Lin :=
  [(0,(p.base:ℤ))] ++ multiplier c p.extra

def ProofData.identity (p : ProofData) (c : Tag) : Quad :=
  [(10368,gap,p.denom c),(-10368*(p.mu:ℤ),mass sites,one)] ++ rows c p.terms ++
  distanceRows p.cap (deviations c) ++ leftover p.squares

def ProofData.ok (p : ProofData) (c : Tag) : Bool :=
  decide (0 < p.base ∧ 0 < p.mu ∧ ceiling (p.denom c) ≤ p.cap ∧ p.cap ≤ 25*p.mu)
    && passes (p.identity c)

def Result (x : Point) (c : Tag) : Prop :=
  0 ≤ eval x gap ∧ test x sites ≤ 25*eval x gap ∧ norm2 x c ≤ 5184*eval x gap

theorem norm2_pos (x : Point) (c : Tag) : 0 ≤ norm2 x c := by
  apply List.sum_nonneg
  intro v hv
  rcases List.mem_map.mp hv with ⟨a,_,rfl⟩
  exact sq_nonneg _

theorem checked (p : ProofData) (c : Tag) (h : p.ok c)
    (x : Point) (hx : Good x) (hc : Best x c) : Result x c := by
  simp only [ProofData.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hbase,hmu,hcap,hup⟩,heq⟩ := h
  have hid := passes_sound _ heq x
  rw [ProofData.identity, val_add, val_add, val_add, rows_eval hx,
    distance_eval, value, value, value, eval_one hx] at hid
  push_cast at hid
  have hn := norm2_pos x c
  have ht := test_pos hx sites
  have hl := leftover_neg x p.squares
  have hr := charge_pos hx hc p.terms
  have hd : 0 < eval x (p.denom c) := by
    rw [ProofData.denom, eval_add, eval, eval, hx.unit, Int.cast_natCast]
    have hh : (0:ℝ) < p.base := by exact_mod_cast hbase
    linarith [multiplier_pos hx hc p.extra]
  have hd' : eval x (p.denom c) ≤ (p.cap:ℝ) := le_trans
    (ceiling_spec hx _) (by exact_mod_cast hcap)
  have hu : (p.cap:ℝ) ≤ 25*(p.mu:ℝ) := by exact_mod_cast hup
  have hm : (0:ℝ) < p.mu := by exact_mod_cast hmu
  have hcp := lt_of_lt_of_le hd hd'
  have main : 10368*p.mu*test x sites + 2*p.cap*norm2 x c ≤
      10368*(eval x gap)*(eval x (p.denom c)) := by
    unfold norm2 test
    linarith only [hid,hl,hr]
  have h1 : 0 ≤ 10368*p.mu*test x sites := by positivity
  have h2 : 0 ≤ 2*p.cap*norm2 x c := by positivity
  have hg : 0 ≤ eval x gap := by
    apply nonneg_of_mul_nonneg_right _ hd
    linarith only [main,h1,h2]
  have le1 := mul_le_mul_of_nonneg_left hd' hg
  have le2 := mul_le_mul_of_nonneg_left hu hg
  refine ⟨hg, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hm
    linarith only [main,h2,le1,le2]
  · apply le_of_mul_le_mul_left _ hcp
    linarith only [main,h1,le1]

end Orchard
