import Ambient

/-! The three-class kernels, and rigidity across the common port. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace Orchard
variable {V : Type} {D : Dist V}

abbrev Hue := Fin 3
def shade (c : Tag) (i : Site) : Hue := ⟨((colors c).getD i.val 0)%3, Nat.mod_lt _ (by decide)⟩
def side (i j : Hue) : ℕ := if i = j then 0 else if i = 1 ∨ j = 1 then 6 else 8
def references : Tag → List Site
  | 0 => [0,2,7]
  | 1 => [0,5,7]
  | 2 => [0,1,7]
  | 3 => [0,1,7]
  | 4 => [0,1,7]
  | 5 => [0,1,7]
  | 6 => [1,0,7]
  | 7 => [1,0,7]
  | 8 => [1,0,7]
  | 9 => [1,0,7]
def rep (c : Tag) (k : Hue) : Site := (references c).getD k.val 0

theorem aim_formula : ∀ c i j, aim c i j = side (shade c i) (shade c j) := by decide +kernel
theorem rep_shade : ∀ c k, shade c (rep c k) = k := by decide +kernel
theorem rep_port : ∀ c, rep c 2 = 7 := by decide +kernel
theorem shade_port : ∀ c, shade c 7 = 2 := by decide +kernel

def first (i : Hue) : ℤ := if i = 1 then 3 else -1
def second (i : Hue) : ℤ := if i = 0 then 1 else if i = 1 then 0 else -1

theorem kernel_formula (a b : Hue) :
    9 - 2*(side a b:ℝ) = (first a:ℝ)*first b + 8*(second a:ℝ)*second b := by
  have h : ∀ i j, 9 - 2*(side i j:ℤ) = first i*first j + 8*second i*second j :=
    by decide +kernel
  exact_mod_cast h a b

def model (l : V → Hue) : Dist V := fun a b => (side (l a) (l b):ℝ)

def signedSum (f : Hue → ℤ) (l : V → Hue) (u : Cloud V) :=
  (u.map fun a => a.2*(f (l a.1):ℝ)).sum

theorem model_energy (l : V → Hue) (u v : Cloud V) :
    energy (model l) u v =
    signedSum first l u * signedSum first l v + 8*signedSum second l u * signedSum second l v := by
  have hi (a : V × ℝ) :
      (v.map fun b => a.2*b.2*(9-2*model l a.1 b.1)).sum =
        a.2*first (l a.1)*signedSum first l v + 8*a.2*second (l a.1)*signedSum second l v := by
    induction v with
    | nil => simp [signedSum]
    | cons p r ih =>
      simp only [signedSum] at ih ⊢
      rw [List.map_cons,List.sum_cons, ih, List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      unfold model
      rw [kernel_formula]
      ring
  induction u with
  | nil => simp [energy,signedSum]
  | cons p r ih =>
    change (v.map fun b => p.2*b.2*(9-2*model l p.1 b.1)).sum + energy (model l) r v = _
    rw [hi,ih]
    simp only [signedSum, List.map_cons, List.sum_cons]
    ring

theorem model_admissible (l : V → Hue) : Admissible (model l) := by
  constructor
  · intro a; simp [model, side]
  · intro a b
    have h : ∀ i j, side i j = side j i := by decide +kernel
    unfold model
    rw [h (l a) (l b)]
  · intro a b; unfold model; positivity
  · intro a b c
    have h : ∀ i j k, side i k ≤ side i j + side j k := by decide +kernel
    unfold model
    exact_mod_cast h (l a) (l b) (l c)
  · intro a b c d'
    have h : ∀ i j k n, side i j * side k n ≤ side i k * side j n + side i n * side j k :=
      by decide +kernel
    unfold model
    exact_mod_cast h (l a) (l b) (l c) (l d')
  · intro u _
    rw [model_energy]
    nlinarith [sq_nonneg (signedSum first l u),sq_nonneg (signedSum second l u)]

/-- A zero-energy measure of mass eight has no positive first-order violation
in the direction of any extra point z. No differentiability is used. -/
theorem contact (h : Admissible D) (a b c z : V)
    (hab : D a b = 6) (hac : D a c = 8) (hbc : D b c = 6) :
    3*D a z+2*D b z+3*D c z ≤ 36 := by
  by_contra! hh
  let t := (3*D a z+2*D b z+3*D c z-36)/9
  have ht : 0 < t := by unfold t; linarith
  have he := h.cop [(a,3),(b,2),(c,3),(z,t)] (by simp [ht.le])
  simp only [energy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    h.diag,h.symm b a,h.symm c a,h.symm c b,h.symm z a,h.symm z b,h.symm z c,
    hab,hac,hbc] at he
  have hh' : 9*t = 3*D a z + 2*D b z + 3*D c z - 36 := by unfold t; ring
  have hm := congrArg (fun w : ℝ => w*t) hh'
  dsimp only at hm
  nlinarith only [he,hm,mul_pos ht ht]

theorem anchor (h : Admissible D) (a b c s t : V)
    (hab : D a b = 6) (hac : D a c = 8) (hbc : D b c = 6)
    (hst : D s t = 6) (hsc : D s c = 8) (htc : D t c = 6) :
    D a s = 0 ∧ D b t = 0 := by
  have hs := contact h a b c s hab hac hbc
  have ht := contact h a b c t hab hac hbc
  have ha : D a s = 0 := by
    apply le_antisymm _ (h.pos _ _)
    linarith [h.tri a s b,h.symm c s,h.symm s b]
  have hu := h.replace ha t
  exact ⟨ha, le_antisymm (by linarith [h.symm c t]) (h.pos _ _)⟩

theorem Fits.at_rep {f : Site → V} {c : Tag} (hf : Fits D f c) (a b : Hue) :
    D (f (rep c a)) (f (rep c b)) = (side a b : ℝ) := by
  rw [hf,aim_formula,rep_shade,rep_shade]

theorem Fits.to_rep {f : Site → V} {c : Tag} (hf : Fits D f c) (a : Site) :
    D (f a) (f (rep c (shade c a))) = 0 := by
  rw [hf,aim_formula,rep_shade]
  simp [side]

theorem glued (h : Admissible D) {f g : Site → V} {c k : Tag}
    (hf : Fits D f c) (hg : Fits D g k) (hp : f 7 = g 7) (i j : Site) :
    D (f i) (g j) = (side (shade c i) (shade k j) : ℝ) := by
  have he : f (rep c 2) = g (rep k 2) := by rw [rep_port,rep_port,hp]
  have h02 : (0:Hue) ≠ 2 := by decide
  have h21 : (2:Hue) ≠ 1 := by decide
  have h12 : (1:Hue) ≠ 2 := by decide
  have ha := anchor h (f (rep c 0)) (f (rep c 1)) (f (rep c 2))
    (g (rep k 0)) (g (rep k 1))
    (by rw [hf.at_rep]; norm_num [side,h02,h21,h12]) (by rw [hf.at_rep]; norm_num [side,h02,h21,h12])
    (by rw [hf.at_rep]; norm_num [side,h02,h21,h12]) (by rw [hg.at_rep]; norm_num [side,h02,h21,h12])
    (by rw [he,hg.at_rep]; norm_num [side,h02,h21,h12]) (by rw [he,hg.at_rep]; norm_num [side,h02,h21,h12])
  have hz (t : Hue) : D (f (rep c t)) (g (rep k t)) = 0 := by
    have tr : ∀ a : Hue, a = 0 ∨ a = 1 ∨ a = 2 := by decide +kernel
    rcases tr t with rfl | rfl | rfl
    · exact ha.1
    · exact ha.2
    · rw [he,h.diag]
  rw [h.replace (hf.to_rep i), h.symm, h.replace (hg.to_rep j),
    ← h.replace (hz (shade k j)), h.symm, hf.at_rep]

end Orchard
