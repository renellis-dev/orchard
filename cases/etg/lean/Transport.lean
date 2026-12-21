import Certificate
import Mathlib.Data.Finset.Max
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Basic

/-! Four explicit permutations transfer the three certified inequalities
to every maximizing template. No strict tie-breaking is required. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace Orchard

abbrev Sym := Fin 4

def images : Sym → List Site
  | 0 => [0,1,2,3,4,5,6,7]
  | 1 => [1,0,6,5,4,3,2,7]
  | 2 => [1,0,3,2,4,6,5,7]
  | 3 => [0,1,5,6,4,2,3,7]

def action : Sym → List Tag
  | 0 => [0,1,2,3,4,5,6,7,8,9]
  | 1 => [1,0,9,8,7,6,5,4,3,2]
  | 2 => [0,1,6,7,8,9,2,3,4,5]
  | 3 => [1,0,5,4,3,2,9,8,7,6]

def perm (g : Sym) (i : Site) := (images g).getD i.val 0
def act (g : Sym) (i : Tag) := (action g).getD i.val 0
def move (g : Sym) (t : Pair) : Pair :=
  (min (perm g t.1) (perm g t.2),max (perm g t.1) (perm g t.2))

theorem pairs_perm : ∀ g, (pairs.map (move g)).Perm pairs := by decide +kernel
theorem edges_perm : ∀ g, (edges.map (move g)).Perm edges := by decide +kernel
theorem sites_perm : ∀ g, (sites.map (perm g)).Perm sites := by decide +kernel
theorem moves_aim : ∀ (g : Sym) (c : Tag) (t : Pair), t ∈ pairs →
    aim (act g c) (move g t).1 (move g t).2 = aim c t.1 t.2 := by decide +kernel

theorem covers : ∀ c : Tag, ∃ g : Sym, act g 0 = c ∨ act g 2 = c ∨ act g 3 = c :=
  by decide +kernel

def decode (k : ℕ) := pairs.getD (k-1) (0,0)
theorem decode_ok : ∀ i j : Site, i ≠ j →
    decode (slot i j) = (i,j) ∨ decode (slot i j) = (j,i) := by decide +kernel

noncomputable def pull (x : Point) (g : Sym) (k : ℕ) : ℝ :=
  if k = 0 then 1 else d x (perm g (decode k).1) (perm g (decode k).2)

theorem pull_line (x : Point) (g : Sym) (i j : Site) :
    d (pull x g) i j = d x (perm g i) (perm g j) := by
  by_cases h : i = j
  · subst j; rw [d_self, d_self]
  have h0 : slot i j ≠ 0 := by simp [slot]
  simp only [d, line, if_neg h, eval, Int.cast_one, one_mul, add_zero]
  change pull x g (slot i j) = d x (perm g i) (perm g j)
  rw [pull,if_neg h0]
  rcases decode_ok i j h with he | he
  · rw [he]
  · rw [he]
    exact d_symm _ _ _

theorem pull_move (x : Point) (g : Sym) (t : Pair) :
    d (pull x g) t.1 t.2 = d x (move g t).1 (move g t).2 := by
  rw [pull_line]
  unfold move
  rcases le_total (perm g t.1) (perm g t.2) with h | h
  · simp [min_eq_left h,max_eq_right h]
  · simp only [min_eq_right h,max_eq_left h]; exact d_symm _ _ _

theorem flat_eval {α : Type} (x : Point) (l : List α) (f : α → Lin) :
    eval x (l.flatMap f) = (l.map fun t => eval x (f t)).sum := by
  induction l with
  | nil => simp [eval]
  | cons t r ih => simp [ih]

theorem mass_eq (x : Point) (hx : x 0 = 1) (l : List Site) :
    test x l = 9 * (l.length:ℝ) * l.length -
      2 * (l.map fun i => (l.map fun j => d x i j).sum).sum := by
  simp only [test, mass, eval_add, eval_scale, flat_eval, eval, hx, to_d]
  push_cast
  ring

theorem pull_test {x : Point} (hx : Good x) (g : Sym) (l : List Site) :
    test (pull x g) l = test x (l.map (perm g)) := by
  rw [mass_eq _ (by simp [pull]), mass_eq _ hx.unit]
  simp only [List.length_map, List.map_map, Function.comp_def,pull_line]

theorem good_pull {x : Point} (hx : Good x) (g : Sym) : Good (pull x g) := by
  constructor
  · simp [pull]
  · intro k
    unfold pull
    split
    · norm_num
    · exact d_box hx _ _
  · intros; simp only [pull_line]; exact hx.tri _ _ _
  · intros; simp only [pull_line]; exact hx.pto _ _ _ _
  · intro r s a b ha hb
    simp only [pull_test hx,List.map_append]
    exact hx.cop _ _ _ _ ha hb

theorem same_test {x : Point} (hx : Good x) (g : Sym) :
    test (pull x g) sites = test x sites := by
  rw [pull_test hx, mass_eq _ hx.unit, mass_eq _ hx.unit]
  have h := sites_perm g
  have hi (i : Site) :
      ((sites.map (perm g)).map fun j => d x i j).sum = (sites.map fun j => d x i j).sum :=
    (h.map (d x i)).sum_eq
  simp only [h.length_eq,hi]
  rw [(h.map (fun i => (sites.map fun j => d x i j).sum)).sum_eq]

theorem transfer_sum (g : Sym) (l : List Pair) (hl : (l.map (move g)).Perm l)
    (f h : Pair → ℝ) (he : ∀ t ∈ l, f t = h (move g t)) :
    (l.map f).sum = (l.map h).sum := by
  rw [← (hl.map h).sum_eq,List.map_map, List.map_congr_left (g:=h ∘ move g) he]

theorem pull_score (x : Point) (g : Sym) (c : Tag) :
    eval (pull x g) (score c) = eval x (score (act g c)) := by
  unfold score
  rw [flat_eval,flat_eval]
  apply transfer_sum g pairs (pairs_perm g)
  intro t ht
  simp only [eval_scale,to_d,pull_move,moves_aim g c t ht]

theorem pull_gap (x : Point) (g : Sym) : eval (pull x g) gap = eval x gap + 96*(1-x 0) := by
  have he : eval (pull x g) (walk edges) = eval x (walk edges) := by
    unfold walk
    rw [flat_eval,flat_eval]
    apply transfer_sum g edges (edges_perm g)
    intro t _
    exact pull_move x g t
  simp only [gap,eval_add,eval_scale,he,one,eval]
  have h0 : pull x g 0 = 1 := by simp [pull]
  rw [h0]
  push_cast
  ring

theorem norm_eq {x : Point} (hx : Good x) (c : Tag) :
    norm2 x c = (pairs.map fun t => (d x t.1 t.2 - aim c t.1 t.2)^2).sum := by
  unfold norm2 deviations
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp [Function.comp_def, eval, hx.unit, d, sub_eq_add_neg]

theorem pull_norm {x : Point} (hx : Good x) (g : Sym) (c : Tag) :
    norm2 (pull x g) c = norm2 x (act g c) := by
  rw [norm_eq (good_pull hx g),norm_eq hx]
  apply transfer_sum g pairs (pairs_perm g)
  intro t ht
  simp only [pull_move,moves_aim g c t ht]

def Cell (c : Tag) := ∀ x, Good x → Best x c → Result x c

theorem transfer {c : Tag} (hc : Cell c) (g : Sym) : Cell (act g c) := by
  intro x hx hb
  have hbest : Best (pull x g) c := by
    intro j
    rw [pull_score,pull_score]
    exact hb _
  have h := hc _ (good_pull hx g) hbest
  simpa only [Result, pull_gap, hx.unit, sub_self, mul_zero, add_zero, same_test hx,
    pull_norm hx] using h

theorem all_cells (h0 : Cell 0) (h2 : Cell 2) (h3 : Cell 3) (c : Tag) : Cell c := by
  obtain ⟨g, hg⟩ := covers c
  rcases hg with rfl | rfl | rfl
  · exact transfer h0 g
  · exact transfer h2 g
  · exact transfer h3 g

theorem best_exists (x : Point) : ∃ c, Best x c := by
  obtain ⟨c,_,hc⟩ := Finset.exists_max_image Finset.univ (fun c : Tag => eval x (score c))
    (Finset.univ_nonempty)
  exact ⟨c, fun j => hc j (Finset.mem_univ j)⟩

end Orchard
