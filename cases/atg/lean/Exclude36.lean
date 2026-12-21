import Tags
import Cube

open Matrix Finset
open scoped BigOperators Matrix
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace ExactExtraction
variable {m n : ℕ}


/-- For each pair of masks these two linear forms vanish off their
respective masks. Their sum is a nonzero multiple of one coordinate. -/
abbrev Certificate := (ℕ × ℕ) × Form × Form

def checks : List Certificate := [
  ((85,170),(1,1,0,0),(1,-1,0,0)),
  ((51,204),(1,0,1,0),(1,0,-1,0)),
  ((15,240),(1,0,0,1),(1,0,0,-1)),
  ((153,102),(0,1,1,0),(0,1,-1,0)),
  ((165,90),(0,1,0,1),(0,1,0,-1)),
  ((195,60),(0,0,1,1),(0,0,1,-1)),
  ((233,151),(1,-1,-1,-1),(1,1,1,1)),
  ((214,107),(1,1,-1,-1),(1,-1,1,1)),
  ((182,109),(1,-1,1,-1),(1,1,-1,1)),
  ((121,158),(1,1,1,-1),(1,-1,-1,1)),
  ((107,151),(-1,1,-1,-1),(1,1,1,1)),
  ((214,233),(1,1,-1,-1),(-1,1,1,1)),
  ((158,109),(-1,1,1,-1),(1,1,-1,1)),
  ((121,182),(1,1,1,-1),(-1,1,-1,1)),
  ((109,151),(-1,-1,1,-1),(1,1,1,1)),
  ((182,233),(1,-1,1,-1),(-1,1,1,1)),
  ((158,107),(-1,1,1,-1),(1,-1,1,1)),
  ((121,214),(1,1,1,-1),(-1,-1,1,1)),
  ((121,151),(-1,-1,-1,1),(1,1,1,1)),
  ((158,233),(1,-1,-1,1),(-1,1,1,1)),
  ((182,107),(-1,1,-1,1),(1,-1,1,1)),
  ((109,214),(1,1,-1,1),(-1,-1,1,1)),
  ((233,127),(1,-1,-1,-1),(3,1,1,1)),
  ((214,191),(1,1,-1,-1),(3,-1,1,1)),
  ((182,223),(1,-1,1,-1),(3,1,-1,1)),
  ((121,239),(1,1,1,-1),(3,-1,-1,1)),
  ((158,247),(1,-1,-1,1),(3,1,1,-1)),
  ((109,251),(1,1,-1,1),(3,-1,1,-1)),
  ((107,253),(1,-1,1,1),(3,1,-1,-1)),
  ((151,254),(1,1,1,1),(3,-1,-1,-1))]

def supported (k : ℕ) (l : Form) : Prop :=
  ∀ x : Word, cubeForm l x ≠ 0 → k.testBit x.val = true

instance (k : ℕ) (l : Form) : Decidable (supported k l) := by unfold supported; infer_instance

def axis (l : Form) : Prop :=
  (l.1 ≠ 0 ∧ l.2.1 = 0 ∧ l.2.2.1 = 0 ∧ l.2.2.2 = 0) ∨
  (l.1 = 0 ∧ l.2.1 ≠ 0 ∧ l.2.2.1 = 0 ∧ l.2.2.2 = 0) ∨
  (l.1 = 0 ∧ l.2.1 = 0 ∧ l.2.2.1 ≠ 0 ∧ l.2.2.2 = 0) ∨
  (l.1 = 0 ∧ l.2.1 = 0 ∧ l.2.2.1 = 0 ∧ l.2.2.2 ≠ 0)

instance (l : Form) : Decidable (axis l) := by unfold axis; infer_instance

def valid (c : Certificate) : Prop :=
  supported c.1.1 c.2.1 ∧ supported c.1.2 c.2.2 ∧ axis (c.2.1 + c.2.2)

instance (c : Certificate) : Decidable (valid c) := by unfold valid; infer_instance

lemma valid_list : checks.all (fun k => decide (valid k)) = true := by decide +kernel

lemma form_nonzero {l : Form} (hl : axis l)
    {s t u v : ℚ} (ns : s ≠ 0) (nt : t ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0) :
    evaluate l s t u v ≠ 0 := by
  rcases hl with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩ <;>
    simp [evaluate,h1,h2,h3,h4,ns,nt,nu,nv]

lemma no_support_assignment (f : Word → Fin 3)
    {s t u v : ℚ} (ns : s ≠ 0) (nt : t ≠ 0) (nu : u ≠ 0) (nv : v ≠ 0)
    (h : ∀ (k : ℕ) (l : Form), supported k l → evaluate l s t u v ≠ 0 → rich f k) : False := by
  have passes : acceptColor f = true := by
    unfold acceptColor accept
    rw [show requirements = checks.map Prod.fst from rfl, List.all_map]
    apply List.all_eq_true.mpr
    intro c hc
    have data : valid c := of_decide_eq_true (List.all_eq_true.mp valid_list c hc)
    obtain ⟨ha,hb,hax⟩ := data
    have hne := form_nonzero hax ns nt nu nv
    have hadd : evaluate (c.2.1+c.2.2) s t u v =
        evaluate c.2.1 s t u v + evaluate c.2.2 s t u v := by
      simp [evaluate]; ring
    rw [hadd] at hne
    change (allThree _ _ _ c.1.1 || allThree _ _ _ c.1.2) = true
    rw [Bool.or_eq_true]
    by_cases h1 : evaluate c.2.1 s t u v = 0
    · rw [h1,zero_add] at hne
      exact .inr (three f (h _ _ hb hne))
    exact .inl (three f (h _ _ ha h1))
  rw [noColor] at passes
  contradiction

lemma choose_color (P : Leg 3) (hp : Sparse P) (g : Word → Word) (hg : Function.Injective g) :
    ∃ f : Word → Fin 3, ∀ x i, P i x ≠ 0 → f (g x) = i := by
  classical
  have point (y : Word) : ∃ c : Fin 3, ∀ x i, g x = y → P i x ≠ 0 → c = i := by
    by_cases q : ∃ x i, g x = y ∧ P i x ≠ 0
    · obtain ⟨x,i,rfl,hx⟩ := q
      refine ⟨i,fun z j e hn => ?_⟩
      obtain rfl := hg e
      exact uniqueAt hp _ hx hn
    exact ⟨0,fun x i eq hn => False.elim (q ⟨x,i,eq,hn⟩)⟩
  choose f hf using point
  exact ⟨f,fun x i hn => hf _ x i rfl hn⟩

theorem exclude36 : ¬ Extract W 3 6 := by
  intro z
  obtain ⟨P,Q,hp,hq,h⟩ := rigidity unitW rfl z
  obtain ⟨a,b,c,d,ab,bc,cd,⟨s,ns,hs⟩,⟨t,nt,ht⟩,⟨u,nu,hu⟩,⟨v,nv,hv⟩⟩ := four_columns hq h
  have inj := tag_injective hp ab bc cd ns hs ht hu hv
  obtain ⟨f,hf⟩ := choose_color P hp _ inj
  apply no_support_assignment f ns nt nu nv
  intro k l hsup hn i
  have mass : readMass P (wordForm l a b c d) i ≠ 0 := by rwa [eval_mass hs ht hu hv]
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero mass
  change P i x * wordForm l a b c d x ≠ 0 at hx
  obtain ⟨p1,p2⟩ := mul_ne_zero_iff.mp hx
  rw [normalized] at p2
  exact ⟨tag a b c d x,hsup _ (mul_ne_zero_iff.mp p2).2,hf _ _ p1⟩

#print axioms exclude36
end ExactExtraction
