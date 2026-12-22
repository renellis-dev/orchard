import Concentration

namespace Orchard.Agreement
open Finset
abbrev Label := Fin 7

def prior53 (i : Label) : ℕ :=
  [1084,1005,470,429,135,125,90].getD i.val 0

def tab53 (i j : Label) : ℕ :=
  ([[1137,0,0,0,0,0,0],
    [70,935,0,0,0,0,0],
    [470,0,0,0,0,0,0],
    [427,0,2,0,0,0,0],
    [135,0,0,0,0,0,0],
    [125,0,0,0,0,0,0],
    [37,0,0,0,0,0,0]].getD i.val []).getD j.val 0

def row7 (x : Label → Label → ℕ) (i : Label) := ∑ j, x i j
def col7 (x : Label → Label → ℕ) (j : Label) := ∑ i, x i j
def edits7 (x : Label → Label → ℕ) := ∑ i, (row7 x i - prior53 i)
def dot7 (x : Label → Label → ℕ) := ∑ i, row7 x i * col7 x i
def diag7 (x : Label → Label → ℕ) := ∑ i, x i i
def size7 (x : Label → Label → ℕ) := ∑ i, row7 x i

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
theorem prior_checks :
    ∑ i, prior53 i = 3338 ∧
    (∀ i, prior53 i ≤ 1084) ∧
    (∀ i j, i ≠ j → prior53 i + prior53 j ≤ 2089) := by
  decide +kernel

theorem witness53 :
    size7 tab53 = 3338 ∧
    diag7 tab53 = 2072 ∧
    dot7 tab53 = 3670552 ∧
    edits7 tab53 = 53 := by
  decide +kernel

theorem witness_printed :
    62065*size7 tab53 ≤ 100000*diag7 tab53 ∧
    100000*diag7 tab53 ≤ 62075*size7 tab53 ∧
    (4344105 : ℚ)/10000000 ≤
      kappa (diag7 tab53 : ℚ) (size7 tab53 - (diag7 tab53 : ℚ)) (dot7 tab53) ∧
    kappa (diag7 tab53 : ℚ) (size7 tab53 - (diag7 tab53 : ℚ)) (dot7 tab53) ≤
      (4344115 : ℚ)/10000000 := by
  obtain ⟨hN,hD,hS,_⟩ := witness53
  rw [hN,hD,hS]
  unfold kappa
  norm_num

end Orchard.Agreement
