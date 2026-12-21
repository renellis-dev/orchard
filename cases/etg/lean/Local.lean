import Cell0
import Cell2
import Cell3
import Transport

/-! In scaled units each half has sharp sum 96. The norm estimate
identifies the entire equality set, not just one optimizer. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Orchard

theorem local_estimate (x : Point) (hx : Good x) :
    ∃ c, Best x c ∧ Result x c := by
  obtain ⟨c,hc⟩ := best_exists x
  exact ⟨c,hc,all_cells cell0 cell2 cell3 c x hx hc⟩

theorem per_coordinate {x : Point} (hx : Good x) (c : Tag) (i j : Site) :
    (d x i j - aim c i j)^2 ≤ norm2 x c := by
  rw [norm_eq hx]
  have all : ∀ i j : Site, i ≠ j → (i,j) ∈ pairs ∨ (j,i) ∈ pairs := by decide +kernel
  have sym : ∀ (k : Tag) (i j : Site), aim k i j = aim k j i := by decide +kernel
  by_cases h : i=j
  · subst j
    rw [d_self, show aim c i i = 0 by simp [aim]]
    simp only [Nat.cast_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow]
    rw [← norm_eq hx]
    exact norm2_pos _ _
  apply List.single_le_sum
  · intro v hv
    rcases List.mem_map.mp hv with ⟨p,_,rfl⟩
    exact sq_nonneg _
  · apply List.mem_map.mpr
    rcases all i j h with h|h
    · exact ⟨(i,j),h,rfl⟩
    · refine ⟨(j,i),h,?_⟩
      simp only [d_symm x j i, sym c j i]

theorem edge_count : ∀ c : Tag, (edges.map fun p => aim c p.1 p.2).sum = 96 :=
  by decide +kernel

theorem gap_eq {x : Point} (hx : Good x) :
    eval x gap = 96 - (edges.map fun p => d x p.1 p.2).sum := by
  simp only [gap,eval_add,eval_scale,eval_one hx,walk,flat_eval,to_d]
  push_cast
  ring

theorem half_iff (x : Point) (hx : Good x) :
    0 ≤ eval x gap ∧ (eval x gap = 0 ↔ ∃ c : Tag, ∀ i j, d x i j = (aim c i j : ℝ)) := by
  obtain ⟨c,_,hg,_,hn⟩ := local_estimate x hx
  refine ⟨hg, ?_, ?_⟩
  · intro he
    refine ⟨c, fun i j => ?_⟩
    have hb := per_coordinate hx c i j
    rw [he,mul_zero] at hn
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (hb.trans hn) (sq_nonneg _)))
  · rintro ⟨k,hk⟩
    rw [gap_eq hx]
    simp only [hk]
    have hh : ((edges.map fun p => aim k p.1 p.2).sum : ℝ) = 96 := by
      rw [edge_count]
      norm_num
    have cg (l : List ℕ) : (l.sum : ℝ) = (l.map fun a : ℕ => (a:ℝ)).sum := by
      induction l with
      | nil => simp
      | cons h t ih => simp [ih]
    rw [cg,List.map_map] at hh
    exact sub_eq_zero.mpr hh.symm

end Orchard
