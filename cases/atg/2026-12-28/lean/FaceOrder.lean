import FacePath
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-!
The ordering step includes coincident coordinates. Only the two labels
on the diameter must be distinct. Geometric inputs are stated in Profile.
-/
namespace Orchard.Faces
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

lemma take_lowest (v : ι → ℝ) (n : ℕ) (S : Finset ι) (hs : n ≤ S.card) :
    ∃ L : Finset ι, L ⊆ S ∧ L.card = n ∧
      ∀ x ∈ L, ∀ y ∈ S, y ∉ L → v x ≤ v y := by
  induction n generalizing S with
  | zero => exact ⟨∅,by simp⟩
  | succ n ih =>
    obtain ⟨i,hi,least⟩ := exists_min_image S v (card_pos.mp (by omega))
    have small : n ≤ (S.erase i).card := by rw [card_erase_of_mem hi]; omega
    obtain ⟨T,hT,ctr,st⟩ := ih (S.erase i) small
    have no : i ∉ T := fun h => (mem_erase.mp (hT h)).1 rfl
    refine ⟨insert i T,?_,by rw [card_insert_of_not_mem no,ctr],?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hy
      · exact hi
      · exact (mem_erase.mp (hT hy)).2
    · intro x hx y hy hn
      rw [mem_insert,not_or] at hn
      rcases mem_insert.mp hx with rfl | ht
      · exact least y hy
      · exact st x ht y (mem_erase.mpr ⟨hn.1,hy⟩) hn.2

variable [Fintype ι]

theorem ordered_split {m : ℕ} (v : ι → ℝ) {p q : ι} (e : p ≠ q)
    (hp : ∀ y, v p ≤ v y) (hq : ∀ y, v y ≤ v q)
    (count : Fintype.card ι = 2*m) (hm : 2 ≤ m) :
    ∃ (L : Finset ι) (i j : ι), L.card = m ∧ Lᶜ.card = m ∧ p ∈ L ∧ q ∈ Lᶜ ∧
      i ∈ L ∧ j ∈ Lᶜ ∧ i ≠ p ∧ j ≠ q ∧ v i ≤ v j ∧
      (∀ t ∈ L, v t ≤ v i) ∧ (∀ t ∈ Lᶜ, v j ≤ v t) := by
  let S := ((univ : Finset ι).erase p).erase q
  have hq' : q ∈ (univ : Finset ι).erase p := mem_erase.mpr ⟨Ne.symm e,mem_univ _⟩
  have c : S.card = 2*m-2 := by
    unfold S
    rw [card_erase_of_mem hq',card_erase_of_mem (mem_univ _),card_univ,count]
    omega
  obtain ⟨T,sub,ct,lt⟩ := take_lowest v (m-1) S (by omega)
  have pt : p ∉ T := fun h => (mem_erase.mp (mem_erase.mp (sub h)).2).1 rfl
  have qt : q ∉ T := fun h => (mem_erase.mp (sub h)).1 rfl
  let L := insert p T
  have cl : L.card = m := by unfold L;rw [card_insert_of_not_mem pt,ct];omega
  have cr : Lᶜ.card = m := by rw [card_compl,cl,count];omega
  have pl : p ∈ L := mem_insert_self _ _
  have qr : q ∈ Lᶜ := mem_compl.mpr (by simp [L,Ne.symm e,qt])
  obtain ⟨i,hi,mi⟩ := exists_max_image (L.erase p) v (card_pos.mp (by
    rw [card_erase_of_mem pl,cl];omega))
  obtain ⟨j,hj,mj⟩ := exists_min_image (Lᶜ.erase q) v (card_pos.mp (by
    rw [card_erase_of_mem qr,cr];omega))
  obtain ⟨ip,il⟩ := mem_erase.mp hi
  obtain ⟨jq,jr⟩ := mem_erase.mp hj
  have it : i ∈ T := (mem_insert.mp il).resolve_left ip
  have jt : j ≠ p ∧ j ∉ T := by
    have z := mem_compl.mp jr
    rw [show L = insert p T from rfl,mem_insert,not_or] at z
    exact z
  have js : j ∈ S := mem_erase.mpr ⟨jq,mem_erase.mpr ⟨jt.1,mem_univ _⟩⟩
  refine ⟨L,i,j,cl,cr,pl,qr,il,jr,ip,jq,lt i it j js jt.2,?_,?_⟩
  · intro t ht
    by_cases h : t = p
    · rw [h]; exact hp _
    · exact mi t (mem_erase.mpr ⟨h,ht⟩)
  · intro t ht
    by_cases h : t = q
    · rw [h]; exact hq _
    · exact mj t (mem_erase.mpr ⟨h,ht⟩)

lemma coord_zero {d : ℝ} (hd : 8 ≤ d) : coordinate d 0 = 15/4 := by
  unfold coordinate pick
  rw [if_pos (by linarith : 0 ≤ d/2)]
  apply max_eq_left
  rw [div_le_iff₀ (by linarith : 0 < d+2)]
  linarith

lemma coord_end {d : ℝ} (hd : 8 ≤ d) : coordinate d d = d-15/4 := by
  have e := coord_zero hd
  unfold coordinate at *
  rw [if_pos (by linarith : 0 ≤ d/2)] at e
  rw [if_neg (by linarith : ¬d ≤ d/2),sub_self,e]

theorem large_diameter {m : ℕ} {d : ℝ} {s u F : ι → ℝ}
    {f : ι → ℝ → ℝ} {p q : ι}
    (hm : 9 ≤ m) (count : Fintype.card ι = 2*m) (hd : 8 ≤ d)
    (profiles : ∀ i, Profile d (s i) (u i) (f i))
    (nn : ∀ i h, Window d h → 0 ≤ f i h)
    (sp : s p = 0) (sq : s q = d)
    (ep : ∀ h, Window d h → f p h = h)
    (eq : ∀ h, Window d h → f q h = d-h)
    (faces : ∀ i h, Window d h → F i ≤ (∑ j, f j h) - f i h) :
    ∑ i, F i ≤ 2*m*((m:ℝ)-1)*(d+1) := by
  let v := fun i => coordinate d (s i)
  have gates : ∀ i, Gate d (v i) (f i) := fun i => position_gate hd (profiles i) (nn i)
  have wp : v p = 15/4 := by unfold v;rw [sp,coord_zero hd]
  have wq : v q = d-15/4 := by unfold v;rw [sq,coord_end hd]
  have hp : ∀ y, v p ≤ v y := fun y => wp.symm ▸ (gates y).pos.1
  have hq : ∀ y, v y ≤ v q := fun y => wq.symm ▸ (gates y).pos.2
  have neq : p ≠ q := by intro e;rw [e] at sp;linarith
  obtain ⟨L,i,j,cl,cr,pl,qr,il,jr,ip,jq,ab,hi,hj⟩ :=
    ordered_split v neq hp hq count (by omega)
  let x := fun t => f t (v i)
  let y := fun t => f t (v j)
  have wa := (gates i).pos
  have wb := (gates j).pos
  have left : Half L x y p i d (v i) (v j) (err d) := by
    refine ⟨wa,wb,pl,il,ip,ep _ wa,ep _ wb,?_,?_,(gates i).near,(gates i).short,?_⟩
    · exact fun t ht => (gates t).forward _ wa (hi t ht)
    · exact fun t ht => (gates t).forward _ wb ((hi t ht).trans ab)
    · have h := (gates i).lip _ wb
      rw [abs_of_nonneg (sub_nonneg.mpr ab)] at h
      exact h
  have right : Half Lᶜ y x q j d (d-v j) (d-v i) (err d) := by
    refine ⟨reverse_window wb,reverse_window wa,qr,jr,jq,eq _ wb,eq _ wa,?_,?_,?_,?_,?_⟩
    · exact fun t ht => (gates t).backward _ wb (hj t ht)
    · exact fun t ht => (gates t).backward _ wa (ab.trans (hj t ht))
    · rw [sub_sub_cancel,min_comm];exact (gates j).near
    · rw [sub_sub_cancel,min_comm];exact (gates j).short
    · have h := (gates j).lip _ wa
      rw [abs_of_nonpos (sub_nonpos.mpr ab)] at h
      unfold x y
      linarith only [h]
  rw [← Finset.sum_add_sum_compl L F]
  apply all_deletions hm cl cr (diameter_errors hd) left right
  · intro t _
    rw [Finset.sum_add_sum_compl]
    exact faces t _ wb
  · intro t _
    rw [Finset.sum_add_sum_compl]
    exact faces t _ wa

end
end Orchard.Faces
