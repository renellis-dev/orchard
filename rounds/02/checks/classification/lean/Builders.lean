import Endpoints

namespace Orchard.Agreement
open Finset
variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
  [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
variable {u v : ι}

def edge (u v : ι) (e : 𝕜) (i j : ι) :=
  if i=u then if j=v then e else 0 else 0

def two (u v : ι) (a b : 𝕜) (i : ι) :=
  if i=u then a else if i=v then a else b

omit [Fintype ι] [IsStrictOrderedRing 𝕜] in
theorem edge_ok (ne : u ≠ v) {e : 𝕜} (he : 0 ≤ e) :
    (∀ i j, 0 ≤ edge u v e i j) ∧ (∀ i, edge u v e i i = 0) := by
  constructor
  · intro i j
    simp only [edge]
    split_ifs <;> first | exact he | exact le_rfl
  · intro i
    by_cases hj : i=u
    · subst i; simp [edge,ne]
    · simp [edge,hj]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem edge_out (u v : ι) (e : 𝕜) (i : ι) :
    out (edge u v e) i = if i=u then e else 0 := by
  by_cases hu : i=u <;> simp [edge,out,hu]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem edge_inc (u v : ι) (e : 𝕜) (i : ι) :
    inc (edge u v e) i = if i=v then e else 0 := by
  simp [edge,inc]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem edge_err (u v : ι) (e : 𝕜) :
    err (edge u v e) = e := by simp [err,edge_out]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem edge_dot (ne : u ≠ v) (e : 𝕜) (d : ι → 𝕜) :
    dot d (edge u v e) = (∑ i, d i ^ 2) + e * (d u + d v) := by
  have h (i : ι) : (d i + out (edge u v e) i) * (d i + inc (edge u v e) i) =
      d i^2 + (if i=u then e*d u else 0) + (if i=v then e*d v else 0) := by
    by_cases a : i=u
    · subst i; simp [edge_out,edge_inc,ne];ring
    · by_cases b : i=v
      · subst i; simp [edge_out,edge_inc,Ne.symm ne];ring
      · simp [edge_out,edge_inc,a,b,pow_two]
  simp_rw [dot,h,sum_add_distrib]
  simp [mul_add,add_assoc]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem sum_two (ne : u ≠ v) (a b : 𝕜) :
    (∑ i, two u v a b i) = 2*a + ((Fintype.card ι:𝕜)-2)*b := by
  have h (i : ι) : two u v a b i =
      b + (if i=u then a-b else 0) + (if i=v then a-b else 0) := by
    by_cases hu : i=u
    · subst i; simp [two,ne]
    · simp only [two,if_neg hu];split_ifs <;>ring
  simp_rw [h,sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,nsmul_eq_mul]
  ring

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
theorem sum_two_dot (ne : u ≠ v) (a b e : 𝕜) :
    dot (two u v a b) (edge u v e) =
      2*a^2 + ((Fintype.card ι:𝕜)-2)*b^2 + 2*e*a := by
  have h (i) : (two u v a b i)^2 = two u v (a^2) (b^2) i := by
    simp only [two]; split_ifs <;>rfl
  rw [edge_dot ne]
  simp_rw [h]
  rw [sum_two ne]
  simp [two, Ne.symm ne]
  ring

def Attain (ι : Type*) [Fintype ι] (D E S : 𝕜) : Prop :=
  ∃ (d : ι → 𝕜) (q : ι → ι → 𝕜),
  (∀ i, 0 ≤ d i) ∧ (∀ i j, 0 ≤ q i j) ∧ (∀ i, q i i = 0) ∧
  mass d = D ∧ err q = E ∧ dot d q = S

omit [IsStrictOrderedRing 𝕜] in
theorem attain_two (ne : u ≠ v) {a b e : 𝕜}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e) :
    Attain ι (2*a + ((Fintype.card ι:𝕜)-2)*b) e
    (2*a^2 + ((Fintype.card ι:𝕜)-2)*b^2 + 2*e*a) := by
  obtain ⟨hq,hz⟩ := edge_ok ne he
  refine ⟨two u v a b,edge u v e,?_,hq,hz,sum_two ne a b,edge_err u v e,sum_two_dot ne a b e⟩
  intro i
  simp only [two]
  split_ifs <;>first |exact ha|exact hb

theorem attain_few (ne : u ≠ v) {D E t : 𝕜} (he : 0 ≤ E)
    (hsmall : E ≤ 2*t) (ht : (Fintype.card ι:𝕜)*t=D+E) :
    Attain ι D E ((Fintype.card ι:𝕜)*t^2-E^2/2) := by
  have e := attain_two ne (a:=t-E/2) (b:=t) (by linarith) (by linarith) he
  rw [show 2*(t-E/2)+((Fintype.card ι:𝕜)-2)*t=D by linarith,
      show 2*(t-E/2)^2+((Fintype.card ι:𝕜)-2)*t^2+2*E*(t-E/2)=
           (Fintype.card ι:𝕜)*t^2-E^2/2 by ring] at e
  exact e

omit [IsStrictOrderedRing 𝕜] in
theorem attain_many (ne : u ≠ v) {D E t : 𝕜} (he : 0 ≤ E)
    (ht : ((Fintype.card ι:𝕜)-2)*t=D) (hp : 0 ≤ t) :
    Attain ι D E (((Fintype.card ι:𝕜)-2)*t^2) := by
  have e := attain_two ne (a:=0) (b:=t) le_rfl hp he
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,zero_add,ht] using e

/-- A two-direction error on the same pair, with the diagonal
    concentrated at the first member. Provides upper extremizers. -/
theorem attain_split (ne : u ≠ v) {D a b : 𝕜}
    (hd : 0 ≤ D) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Attain ι D (a+b) ((D+a)*(D+b)+b*a) := by
  let d (i : ι) := if i=u then D else 0
  let q (i j : ι) := edge u v a i j + edge v u b i j
  have o (i) : out q i = (if i=u then a else 0) + (if i=v then b else 0) := by
    rw [← edge_out u v,← edge_out v u]
    simp [q,out,sum_add_distrib]
  have c (i) : inc q i = (if i=v then a else 0) + (if i=u then b else 0) := by
    rw [← edge_inc u v,← edge_inc v u]
    simp [q,inc,sum_add_distrib]
  obtain ⟨qa,za⟩ := edge_ok ne ha
  obtain ⟨qb,zb⟩ := edge_ok (Ne.symm ne) hb
  refine ⟨d,q,?_,fun i j => add_nonneg (qa i j) (qb i j),?_,?_,?_,?_⟩
  · intro i; simp only [d];split_ifs <;> first | exact hd | exact le_rfl
  · intro i; simp [q,za,zb]
  · simp [mass,d]
  · simp [err,o,sum_add_distrib]
  · have t (i : ι) : (d i+out q i)*(d i+inc q i) =
        (if i=u then (D+a)*(D+b) else 0) + (if i=v then b*a else 0) := by
      by_cases h : i=u
      · subst i;simp [d,o,c,ne]
      · by_cases g : i=v
        · subst i;simp [d,o,c,Ne.symm ne]
        · simp [d,o,c,g,h]
    simp_rw [dot,t,sum_add_distrib]
    simp

theorem attain_upper (ne : u ≠ v) {D E : 𝕜} (hd : 0 ≤ D) (he : 0 ≤ E) :
    Attain ι D E (((D+E)^2+D^2)/2) := by
  have h := attain_split ne (a:=E/2) (b:=E/2) hd (by linarith) (by linarith)
  rw [show E/2+E/2=E by ring,
      show (D+E/2)*(D+E/2)+E/2*(E/2)=((D+E)^2+D^2)/2 by ring] at h
  exact h
end Orchard.Agreement
