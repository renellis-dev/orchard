import Arithmetic
import Recovery

/- Bounded integral rows in a box, compared against a column basis.
The explicit matrix equation is the identity decomposition of note G.
Q has already been cleared of denominators using the common factor d. -/
open Module Submodule Finset
noncomputable section
namespace Orchard
variable {ι : Type*} [Fintype ι]

def asColumn (Q : ι → ι → ℤ) (j : ι) (i : ι) : ℚ := Q i j

def boxPair {b : ℕ} (x : ι → Fin b) (Q : ι → ι → ℤ) (j : ι) : ℤ :=
  ∑ i, (x i).val * Q i j

theorem boxPair_bound {b B : ℕ} (x : ι → Fin b) (Q : ι → ι → ℤ)
    (hq : ∀ i j, |Q i j| ≤ B) (j : ι) :
    |boxPair x Q j| ≤ (Fintype.card ι:ℤ) * ((b-1:ℕ) * (B:ℤ)) := by
  unfold boxPair
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [← Finset.card_univ,← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro i _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((x i).val:ℤ))]
  exact mul_le_mul (by exact_mod_cast (show (x i).val ≤ b - 1 by omega))
    (hq i j) (abs_nonneg _) (by positivity)

def boxMap {b : ℕ} (x y : ι → Fin b) : (ι → ℚ) →ₗ[ℚ] ℚ where
  toFun z := ∑ i, (((x i).val:ℚ)-(y i).val)*z i
  map_add' z z' := by simp [mul_add, sum_add_distrib]
  map_smul' a z := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem boxPair_extend {κ : Type*} {b : ℕ} (x y : ι → Fin b) (Q : ι → ι → ℤ)
    (a : κ → ι)
    (hs : Submodule.span ℚ (Set.range (asColumn Q ∘ a)) =
          Submodule.span ℚ (Set.range (asColumn Q)))
    (he : ∀ i, boxPair x Q (a i) = boxPair y Q (a i)) :
    ∀ j, boxMap x y (asColumn Q j) = 0 := by
  have hker : Submodule.span ℚ (Set.range (asColumn Q)) ≤
      LinearMap.ker (boxMap x y) := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    change (∑ j, (((x j).val:ℚ)-(y j).val)*(Q j (a i):ℚ)) = 0
    simp_rw [sub_mul]
    rw [sum_sub_distrib,sub_eq_zero]
    have hv := he i
    unfold boxPair at hv
    exact_mod_cast hv
  exact fun j => hker (Submodule.subset_span (Set.mem_range_self j))

variable [DecidableEq ι]

theorem box_injective {b : ℕ} (x y : ι → Fin b) (Q Z : ι → ι → ℤ)
    (L : ι → ι → ℚ) (m : ℤ) (d E : ℚ)
    (hid : ∀ i j, (if i=j then (1:ℚ) else 0) =
           (Q i j:ℚ)/d + (m:ℚ)*(Z i j:ℚ) + L i j)
    (he : ∀ i j, |L i j| ≤ E)
    (ht : (Fintype.card ι:ℚ) * ((b-1:ℕ):ℚ) < m)
    (hl : (Fintype.card ι:ℚ) * (((b-1:ℕ):ℚ)*E) < 1)
    (hpair : ∀ j, boxMap x y (asColumn Q j) = 0) : x=y := by
  let w (i : ι) : ℤ := ((x i).val:ℤ)-(y i).val
  have hw (i : ι) : |(w i:ℚ)| ≤ ((b-1:ℕ):ℚ) := by
    have hi : |w i| ≤ ((b-1:ℕ):ℤ) := by unfold w; rw [abs_le]; omega
    exact_mod_cast hi
  funext j
  have hp : (∑ i, (w i:ℚ) * ((Q i j:ℚ)/d)) = 0 := by
    simp_rw [← mul_div_assoc]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    have hh : (∑ i, (w i:ℚ) * (Q i j:ℚ)) = 0 := by
      simpa only [w, Int.cast_sub, Int.cast_natCast] using
        (show (∑ i, (((x i).val:ℚ)-(y i).val)*(Q i j:ℚ)) = 0 from hpair j)
    rw [hh,zero_mul]
  have hu := annihilate (fun i => if i=j then (1:ℤ) else 0)
    (fun i => Z i j) w (fun i => (Q i j:ℚ)/d) (fun i => L i j) m
    (fun i => by simpa using hid i j) hp (by positivity : (0:ℚ) ≤ (b-1:ℕ)) hw
    (C:=1) (fun i => by by_cases e : i=j <;> simp [e]) (fun i => he i j)
    (by simpa using ht) hl
  have hz : w j = 0 := by simpa using hu
  apply Fin.ext
  unfold w at hz
  omega


theorem box_rank {b B : ℕ} (Q Z : ι → ι → ℤ)
    (L : ι → ι → ℚ) (m : ℤ) (d E : ℚ)
    (hid : ∀ i j, (if i=j then (1:ℚ) else 0) =
           (Q i j:ℚ)/d + (m:ℚ)*(Z i j:ℚ) + L i j)
    (he : ∀ i j, |L i j| ≤ E)
    (ht : (Fintype.card ι:ℚ) * ((b-1:ℕ):ℚ) < m)
    (hl : (Fintype.card ι:ℚ) * (((b-1:ℕ):ℚ)*E) < 1)
    (hq : ∀ i j, |Q i j| ≤ B) :
    b ^ Fintype.card ι ≤ (2*(Fintype.card ι * ((b-1)*B))+1) ^
      finrank ℚ (Submodule.span ℚ (Set.range (asColumn Q))) := by
  classical
  obtain ⟨κ,a,ha,hspan,hind⟩ := exists_linearIndependent' ℚ (asColumn Q)
  letI : Fintype κ := Fintype.ofInjective a ha
  have hr := finrank_span_eq_card hind
  rw [hspan] at hr
  let R := Fintype.card ι * ((b-1)*B)
  have hb (x : ι → Fin b) (j : ι) : |boxPair x Q j| ≤ (R:ℤ) := by
    simpa only [R, Nat.cast_mul] using boxPair_bound x Q hq j
  let code : (ι → Fin b) → κ → Fin (2*R+1) := fun x i =>
    ⟨(boxPair x Q (a i)+(R:ℤ)).toNat, by have h := abs_le.mp (hb x (a i)); omega⟩
  have hinj : Function.Injective code := by
    intro x y h
    apply box_injective x y Q Z L m d E hid he ht hl
    apply boxPair_extend x y Q a hspan
    intro i
    have hx := abs_le.mp (hb x (a i))
    have hy := abs_le.mp (hb y (a i))
    have hh : (boxPair x Q (a i)+(R:ℤ)).toNat =
              (boxPair y Q (a i)+(R:ℤ)).toNat := congrArg Fin.val (congrFun h i)
    omega
  have h := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at h
  rw [hr]
  exact h

theorem box_fraction {N n t r M : ℕ} (hn : 0 < n)
    (h : (2^n)^N ≤ M^r) (hM : M ≤ 2^(n*t)) : N ≤ t*r := by
  have h1 := h.trans (Nat.pow_le_pow_left hM r)
  rw [← pow_mul, ← pow_mul, mul_assoc n t r] at h1
  have h2 := (Nat.pow_le_pow_iff_right (show 1 < (2:ℕ) by decide)).mp h1
  exact Nat.le_of_mul_le_mul_left h2 hn


theorem identity_fraction {a B c n : ℕ}
    (Q Z : ι → ι → ℤ) (L : ι → ι → ℚ) (d : ℚ)
    (hn : 0 < n) (hc : a+1 ≤ c)
    (hN : Fintype.card ι ≤ 2^(a*n))
    (hid : ∀ i j, (if i=j then (1:ℚ) else 0) =
           (Q i j:ℚ)/d + (2:ℚ)^(c*n)*(Z i j:ℚ) + L i j)
    (he : ∀ i j, |L i j| ≤ 1/(2:ℚ)^(c*n))
    (hq : ∀ i j, |Q i j| ≤ (2:ℤ)^(B*n)) :
    Fintype.card ι ≤ (a+B+3) *
      finrank ℚ (Submodule.span ℚ (Set.range (asColumn Q))) := by
  have ht0 : Fintype.card ι * (2^n-1) < 2^(c*n) := by
    calc
      _ ≤ 2^(a*n)*(2^n-1) := Nat.mul_le_mul_right _ hN
      _ < 2^(a*n)*2^n := Nat.mul_lt_mul_of_pos_left
        (Nat.sub_lt (by positivity) (by decide)) (by positivity)
      _ ≤ 2^(c*n) := by
        rw [← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        simpa [add_mul] using Nat.mul_le_mul_right n hc
  have ht : (Fintype.card ι:ℚ) * ((2^n-1:ℕ):ℚ) < ((2^(c*n):ℤ):ℚ) := by
    exact_mod_cast ht0
  have hl : (Fintype.card ι:ℚ) * (((2^n-1:ℕ):ℚ)*(1/(2:ℚ)^(c*n))) < 1 := by
    rw [← mul_assoc, mul_one_div, div_lt_iff₀ (by positivity), one_mul]
    exact_mod_cast ht0
  have h := box_rank (b:=2^n) (B:=2^(B*n)) Q Z L (2^(c*n)) d (1/(2:ℚ)^(c*n))
    (fun i j => by simpa using hid i j) he ht hl (fun i j => by simpa using hq i j)
  apply box_fraction hn h
  have hmul : Fintype.card ι * ((2^n-1)*2^(B*n)) ≤ 2^((a+B+1)*n) := by
    calc
      _ ≤ 2^(a*n) * (2^n*2^(B*n)) := Nat.mul_le_mul hN
        (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
      _ = _ := by rw [← pow_add,← pow_add]; congr 1; ring
  have hpos : 0 < (2:ℕ)^((a+B+1)*n) := by positivity
  calc
    _ ≤ 4 * 2^((a+B+1)*n) := by omega
    _ = 2^(2+(a+B+1)*n) := by rw [pow_add]; rfl
    _ ≤ 2^(n*(a+B+3)) := by
      apply Nat.pow_le_pow_right (by decide)
      nlinarith

end Orchard
