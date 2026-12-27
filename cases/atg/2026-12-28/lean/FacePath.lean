import FaceSite

/-!
Assemble the diameter estimates of note T with the finite deletion sum.
The CAT inequalities are chord inequalities toward the two endpoints.
They already incorporate f(0) ≤ d and f(d) ≤ d.
-/
namespace Orchard.Faces
noncomputable section

structure Profile (d s u : ℝ) (f : ℝ → ℝ) : Prop where
  ht : u ≤ s
  ht' : u ≤ d-s
  mass : d*u^2 ≤ d*u+s*(d-s)
  tri : ∀ v, Window d v → Triangle d s u v (f v)
  towardD : ∀ v h, Window d v → Window d h → v ≤ h →
    (d-v)*(f h^2-h^2) ≤ (d-h)*(f v^2-v^2)
  towardO : ∀ v h, Window d v → Window d h → h ≤ v →
    v*(f h^2-(d-h)^2) ≤ h*(f v^2-(d-v)^2)
  lip : ∀ v h, Window d v → Window d h → f h ≤ f v + |h-v|

structure Gate (d v : ℝ) (f : ℝ → ℝ) : Prop where
  pos : Window d v
  near : f v ≤ 8/17*min v (d-v) + 169/68
  short : min v (d-v) ≤ 17/4 → f v ≤ 40/9
  forward : ∀ h, Window d h → v ≤ h → f h ≤ h + err d h
  backward : ∀ h, Window d h → h ≤ v → f h ≤ d-h + err d (d-h)
  lip : ∀ h, Window d h → f h ≤ f v + |h-v|

lemma reflected {d s u : ℝ} {f : ℝ → ℝ} (F : Profile d s u f) :
    Profile d (d-s) u (fun x => f (d-x)) where
  ht := F.ht'
  ht' := by rw [sub_sub_cancel]; exact F.ht
  mass := by rw [sub_sub_cancel]; linarith only [F.mass]
  tri := by
    intro v hv
    obtain ⟨p,q,hp,hq,ps,qs,dp,dq,sum,t⟩ := F.tri _ (reverse_window hv)
    refine ⟨q,p,hq,hp,qs,?_,dq,dp,by linarith,?_⟩
    · rw [sub_sub_cancel]; exact ps
    · linarith only [t]
  towardD := by
    intro v h a b e
    have z := F.towardO _ _ (reverse_window a) (reverse_window b) (by linarith)
    simp only [sub_sub_cancel] at z
    exact z
  towardO := by
    intro v h a b e
    have z := F.towardD _ _ (reverse_window a) (reverse_window b) (by linarith)
    simp only [sub_sub_cancel] at z
    exact z
  lip := by
    intro v h a b
    have z := F.lip _ _ (reverse_window a) (reverse_window b)
    rw [show d-h-(d-v) = v-h by ring,abs_sub_comm v h] at z
    exact z

lemma gate_flip {d v : ℝ} {f : ℝ → ℝ}
    (F : Gate d v (fun h => f (d-h))) : Gate d (d-v) f where
  pos := reverse_window F.pos
  near := by rw [sub_sub_cancel,min_comm]; exact F.near
  short := by rw [sub_sub_cancel,min_comm]; exact F.short
  forward := by
    intro h a e
    have z := F.backward _ (reverse_window a) (by linarith)
    simp only [sub_sub_cancel] at z
    exact z
  backward := by
    intro h a e
    have z := F.forward _ (reverse_window a) (by linarith)
    simp only [sub_sub_cancel] at z
    exact z
  lip := by
    intro h a
    have z := F.lip _ (reverse_window a)
    rw [sub_sub_cancel,show d-h-v = (d-v)-h by ring,abs_sub_comm] at z
    exact z

lemma toward {d v h z y : ℝ} (hd : 8 ≤ d) (hv : Window d v) (hh : Window d h)
    (hl : 0 ≤ z) (hz : z ≤ phi d v)
    (hc : (d-v)*(y^2-h^2) ≤ (d-h)*(z^2-v^2)) :
    y ≤ h + err d h := by
  have pd : 0 < d := by linarith
  have pv : 0 < d-v := by linarith [hv.2]
  have ph : 0 ≤ d-h := by linarith [hh.2]
  have a := pow_le_pow_left₀ hl hz 2
  rw [phi_sq pd (by linarith : v ≤ d)] at a
  have b := phi_sq pd (show h ≤ d by linarith)
  have cross : (d-v)*(4*(1-h/d)) = (d-h)*(4*(1-v/d)) := by field_simp; ring
  have w : y^2 ≤ phi d h ^ 2 := by
    apply le_of_mul_le_mul_left _ pv
    rw [b]
    linarith only [hc,mul_le_mul_of_nonneg_left a ph,cross]
  unfold err
  nlinarith only [w,phi_pos d h]

lemma phi_sym {d v : ℝ} (hd : 8 ≤ d) (hv : Window d v) (half : v ≤ d/2) :
    phi d v ≤ phi d (d-v) := by
  have pd : 0 < d := by linarith
  have a := phi_sq pd (show v ≤ d by linarith)
  have b := phi_sq pd (show d-v ≤ d by linarith [hv.1])
  have sq : (phi d v)^2 ≤ (phi d (d-v))^2 := by
    rw [a,b]
    have e : d*(v^2 + 4*(1-v/d)) + (d-2*v)*(d^2-4) =
        d*((d-v)^2 + 4*(1-(d-v)/d)) := by field_simp; ring
    apply le_of_mul_le_mul_left _ pd
    linarith only [e,mul_nonneg (by linarith : 0 ≤ d-2*v) (by nlinarith : 0 ≤ d^2-4)]
  nlinarith only [sq,phi_pos d (d-v)]

lemma build_gate {d s u : ℝ} {f : ℝ → ℝ}
    (hd : 8 ≤ d) (hs : s ≤ d/2) (F : Profile d s u f)
    (hn : ∀ v, Window d v → 0 ≤ f v) :
    Gate d (pick d s) f := by
  let v := pick d s
  have k : v ≤ d/2 := (pick_window hd hs).2
  have w : Window d v := ⟨(pick_window hd hs).1,by linarith⟩
  obtain ⟨a,b,c⟩ := one_position hd hs F.ht F.mass rfl (F.tri v w)
  have hv : min v (d-v) = v := min_eq_left (by linarith)
  refine ⟨w,by rw [hv];exact b,by rw [hv];exact c,?_,?_,fun h z => F.lip _ h w z⟩
  · intro h z h'
    exact toward hd w z (hn v w) a (F.towardD v h w z h')
  · intro h z h'
    have hw := F.towardO v h w z h'
    apply toward hd (reverse_window w) (reverse_window z) (hn v w)
      (a.trans (phi_sym hd w k))
    rw [sub_sub_cancel,sub_sub_cancel]
    exact hw

def coordinate (d s : ℝ) : ℝ :=
  if s ≤ d/2 then pick d s else d-pick d (d-s)

theorem position_gate {d s u : ℝ} {f : ℝ → ℝ}
    (hd : 8 ≤ d) (F : Profile d s u f)
    (hn : ∀ v, Window d v → 0 ≤ f v) :
    Gate d (coordinate d s) f := by
  unfold coordinate
  split
  · rename_i e
    exact build_gate hd e F hn
  · exact gate_flip (build_gate hd (by linarith : d-s ≤ d/2) (reflected F)
      (fun _ hx => hn _ (reverse_window hx)))

end
end Orchard.Faces
