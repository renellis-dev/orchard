import Walsh

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ExactExtraction
variable {m n : ℕ}


/-- A signed half of the eight rows. -/
def profile (a b : Word) (e : ℚ) (x : Word) := W x a + e * W x b

lemma prof_card {a b : Word} (ab : a ≠ b) {e : ℚ} (hs : e = 1 ∨ e = -1) :
    (nz (profile a b e)).card = 4 := by
  unfold profile
  rcases hs with h|h
  · simpa [h] using (walsh_half a b ab).1
  · simpa [h,sub_eq_add_neg] using (walsh_half a b ab).2

lemma prof_excl (a b x : Word) {e : ℚ} (hs : e = 1 ∨ e = -1) :
    profile a b (-e) x ≠ 0 ↔ profile a b e x = 0 := by
  rcases hs with h|h <;> rcases signW x a with ga|ga <;> rcases signW x b with gb|gb <;>
    norm_num [profile,ga,gb,h]

lemma prof_mass {P : Leg m} {a b : Word} {s t : ℚ}
    (hs : ∀ i, (P * W) i a = s) (ht : ∀ i, (P * W) i b = t)
    (e : ℚ) (i : Fin m) : readMass P (profile a b e) i = s + e*t := by
  rw [← hs i, ← ht i, Matrix.mul_apply, Matrix.mul_apply]
  simp only [readMass,profile,mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  ring

lemma five_zero {P : Leg 5} (hp : Sparse P) {a b : Word} (ab : a ≠ b)
    {s t : ℚ} (hs : ∀ i, (P * W) i a = s) (ht : ∀ i, (P * W) i b = t)
    (e : ℚ) (he : e = 1 ∨ e = -1) : s+e*t=0 := by
  by_contra hn
  have hm : ∀ i, readMass P (profile a b e) i ≠ 0 := by
    intro i
    rwa [prof_mass hs ht]
  have hle := (hitbounds hp hm).1
  rw [prof_card ab he] at hle
  omega

lemma few_singletons {P : Leg m} {Q : Leg 5}
    (hp : Sparse P) (hq : Sparse Q) (h : links P Q) : (singles P).card ≤ 1 := by
  by_contra! hh
  obtain ⟨a,b,ab,⟨s,s0,hs⟩,⟨t,_,ht⟩⟩ := get_pair (links_flip h) hp hh
  have h1 := five_zero hq ab hs ht 1 (.inl rfl)
  have h2 := five_zero hq ab hs ht (-1) (.inr rfl)
  apply s0
  linarith

lemma half_single {P : Leg 4} (hp : Sparse P) {a b : Word} (ab : a ≠ b)
    {s t : ℚ} (hs : ∀ i, (P * W) i a = s) (ht : ∀ i, (P * W) i b = t)
    {e : ℚ} (he : e = 1 ∨ e = -1) (hn : s+e*t ≠ 0) :
    (∀ i, (hit P (profile a b e) i).card = 1) ∧
      ∀ x, profile a b e x ≠ 0 → ∃ i, P i x ≠ 0 := by
  have hm : ∀ i, readMass P (profile a b e) i ≠ 0 := by
    intro i
    rwa [prof_mass hs ht]
  exact (hitbounds hp hm).2 (prof_card ab he)

lemma zero_hit {P : Leg m} (i : Fin m) (v : Word → ℚ) (h : readMass P v i = 0) :
    (hit P v i).card ≠ 1 := by
  intro e
  obtain ⟨x,hx⟩ := card_eq_one.mp e
  have hy : x ∈ hit P v i := by simp [hx]
  rw [mass_hit, hx, sum_singleton] at h
  exact mul_ne_zero (mem_hit.mp hy).1 (mem_hit.mp hy).2 h

lemma extremal {P : Leg 4} (hp : Sparse P) {a b : Word} (ab : a ≠ b)
    {s t : ℚ} (hs : ∀ i, (P * W) i a = s) (ht : ∀ i, (P * W) i b = t)
    {e : ℚ} (he : e = 1 ∨ e = -1) (hn : s+e*t ≠ 0) (hz : s+(-e)*t = 0) :
    1 < (singles P).card := by
  have h1 := (half_single hp ab hs ht he hn).1
  have h3 : ∀ i, (supp P i).card ≠ 1 → 3 ≤ (supp P i).card := by
    intro i hi
    let f := hit P (profile a b e) i
    let g := hit P (profile a b (-e)) i
    have hu : f ∪ g = supp P i := by
      ext x
      simp only [f,g, mem_union,mem_hit,mem_supp,prof_excl a b x he]
      by_cases hh : profile a b e x = 0 <;> simp [hh]
    have hd : Disjoint f g := by
      apply disjoint_left.mpr
      intro x hxf hxg
      exact (mem_hit.mp hxf).2 ((prof_excl a b x he).mp (mem_hit.mp hxg).2)
    have hc := card_union_of_disjoint hd
    have hf : f.card = 1 := h1 i
    have hg : g.card ≠ 1 := zero_hit i _ ((prof_mass hs ht (-e) i).trans hz)
    rw [hu] at hc
    omega
  have hc := singles_lower hp 3 h3
  omega

/-- In the mixed case each position is used exactly once within its half. -/
lemma half_total {P : Leg 4} (hp : Sparse P) {a b : Word} (ab : a ≠ b)
    {s t : ℚ} (hs : ∀ i, (P * W) i a = s) (ht : ∀ i, (P * W) i b = t)
    {e : ℚ} (he : e = 1 ∨ e = -1) (hn : s+e*t ≠ 0)
    (x : Word) (hx : profile a b e x ≠ 0) :
    (∑ i, P i x) * profile a b e x = s+e*t := by
  obtain ⟨hits,cover⟩ := half_single hp ab hs ht he hn
  obtain ⟨i,hi⟩ := cover x hx
  have hsum : ∑ j, P j x = P i x := by
    apply Finset.sum_eq_single_of_mem _ (mem_univ _)
    intro j _ hj
    by_contra h
    exact hj (uniqueAt hp x h hi)
  have eq : hit P (profile a b e) i = {x} := by
    symm
    apply eq_of_subset_of_card_le
    · exact singleton_subset_iff.mpr (mem_hit.mpr ⟨hi,hx⟩)
    · simp [hits]
  have hh := prof_mass hs ht e i
  rw [hsum, ← hh, mass_hit, eq, sum_singleton]

lemma mixed_total {P : Leg 4} (hp : Sparse P) {a b : Word} (ab : a ≠ b)
    {s t : ℚ} (hs : ∀ i, (P * W) i a = s) (ht : ∀ i, (P * W) i b = t)
    (hn : s+1*t ≠ 0) (hn' : s+(-1)*t ≠ 0) (x : Word) :
    (∑ i, P i x) = (s * W x a + t * W x b)/2 := by
  by_cases h : profile a b 1 x = 0
  · have g := half_total hp ab hs ht (Or.inr rfl) hn' x ((prof_excl a b x (.inl rfl)).mpr h)
    unfold profile at h g
    rcases signW x a with ya|ya <;> rcases signW x b with yb|yb <;>
      simp [ya,yb] at h g ⊢ <;> linarith
  · have g := half_total hp ab hs ht (Or.inl rfl) hn x h
    unfold profile at h g
    rcases signW x a with ya|ya <;> rcases signW x b with yb|yb <;>
      simp [ya,yb] at h g ⊢ <;> linarith

lemma mixed {P : Leg 4} {Q : Leg 5} (hp : Sparse P) (hq : Sparse Q)
    (h : links P Q) {a b : Word} (ab : a ≠ b)
    {s t : ℚ} (hs : ∀ i, (P * W) i a = s) (ht : ∀ i, (P * W) i b = t)
    (hn : s+1*t ≠ 0) (hn' : s+(-1)*t ≠ 0) : False := by
  let v : Word → ℚ := fun y => ∑ i, (P * W) i y
  have hl : ∀ j, readMass Q v j ≠ 0 := by
    intro j
    have he : readMass Q v j = ∑ i, (P * W * Qᵀ) i j := by
      unfold readMass v
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro y _
      rw [transpose_apply, mul_comm]
    rw [he]
    simp [show ∀ i, (P * W * Qᵀ) i j = 1 from fun i => h i j]
  have van : nz v ⊆ {a,b} := by
    intro y hy
    by_contra en
    simp only [mem_insert, mem_singleton, not_or] at en
    apply mem_nz.mp hy
    calc
      v y = ∑ x, (∑ i, P i x) * W x y := by
        simp only [v, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      _ = (s * (∑ x, W x a * W x y) + t * (∑ x, W x b * W x y))/2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x _
        rw [← Finset.sum_mul, mixed_total hp ab hs ht hn hn']
        ring
      _ = 0 := by simp [walsh_inner, Ne.symm en.1, Ne.symm en.2]
  have bound := (hitbounds hq hl).1.trans (card_le_card van)
  simp [ab] at bound

theorem exclude45 : ¬ Extract W 4 5 := by
  intro a
  obtain ⟨P,Q,hp,hq,h⟩ := rigidity unitW rfl a
  change links P Q at h
  have hf := full_right h
  have b := singles_lower hq 2 (fun i g => by have k := hf i; omega)
  have low := few_singletons hp hq h
  obtain ⟨x,y,xy,⟨s,s0,hs⟩,⟨t,_,ht⟩⟩ := get_pair h hq (by omega)
  by_cases f : s+1*t = 0
  · have g : s+(-1)*t ≠ 0 := by intro hc; apply s0; linarith
    have he := extremal hp xy hs ht (.inr rfl) g (by linarith)
    omega
  by_cases g : s+(-1)*t = 0
  · have he := extremal hp xy hs ht (.inl rfl) f g
    omega
  exact mixed hp hq h xy hs ht f g

#print axioms exclude45
end ExactExtraction
