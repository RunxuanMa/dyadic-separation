import Separation.JumpUniform

/-! # Exact integer certificates on an eight-by-eight grid

The center table rounds distances down in units of 1/4096. The pair table
rounds root-mean-square upper bounds up in units of 1/768, indexed by the
two absolute coordinate gaps. Each entry is checked by squaring.
-/
noncomputable section
namespace Separation.Square.JumpWeights.GridTable
open Finset

def centerFloor (i j : ℕ) : ℕ :=
  ([
    2534, 2202, 1949, 1810, 1810, 1949, 2202, 2534,
    2202, 1810, 1492, 1305, 1305, 1492, 1810, 2202,
    1949, 1492, 1086, 809, 809, 1086, 1492, 1949,
    1810, 1305, 809, 362, 362, 809, 1305, 1810,
    1810, 1305, 809, 362, 362, 809, 1305, 1810,
    1949, 1492, 1086, 809, 809, 1086, 1492, 1949,
    2202, 1810, 1492, 1305, 1305, 1492, 1810, 2202,
    2534, 2202, 1949, 1810, 1810, 1949, 2202, 2534] : List ℕ).getD (8*i+j) 0

def pairCeil (i j : ℕ) : ℕ :=
  ([
    56, 111, 200, 294, 388, 484, 579, 675,
    111, 147, 222, 309, 400, 493, 587, 682,
    200, 222, 278, 351, 433, 520, 610, 702,
    294, 309, 351, 412, 484, 563, 647, 734,
    388, 400, 433, 484, 546, 618, 695, 776,
    484, 493, 520, 563, 618, 682, 752, 828,
    579, 587, 610, 647, 695, 752, 817, 887,
    675, 682, 702, 734, 776, 828, 887, 952] : List ℕ).getD (8*i+j) 0

def count (d : ℕ) := if d = 0 then 8 else 2*(8-d)

def gap (i j : ℕ) := i-j+(j-i)

theorem valid_center : ∀ i j : Fin 8, (centerFloor i j)^2 ≤
    65536*((gap (2*i.val) 7)^2+(gap (2*j.val) 7)^2) := by decide +kernel

theorem valid_pair : ∀ i j : Fin 8, 3072*(3*i.val^2+3*j.val^2+1) ≤
    (pairCeil i j)^2 := by decide +kernel

theorem center_total : ∑ i : Fin 8, ∑ j : Fin 8, centerFloor i j = 99704 := by
  simp only [Fin.sum_univ_eight]
  decide +kernel

theorem pair_total : ∑ i : Fin 8, ∑ j : Fin 8, count i * count j * pairCeil i j = 1651996 := by
  simp only [Fin.sum_univ_eight]
  decide +kernel

theorem gap_sq (i j : ℕ) : (gap i j : ℝ)^2 = ((i:ℝ) - j)^2 := by
  unfold gap
  rcases le_total i j with h|h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

theorem gap_lt (i j : Fin 8) : gap i j < 8 := by unfold gap; omega

/-- Ordered pairs on one eight-cell axis at each absolute index gap. -/
theorem gap_sum (f : ℕ → ℕ) :
    ∑ i : Fin 8, ∑ j : Fin 8, f (gap i j) = ∑ d : Fin 8, count d * f d := by
  conv_rhs =>
    rw [Fin.sum_univ_eight]
    change 8*f 0 + 14*f 1 + 12*f 2 + 10*f 3 + 8*f 4 + 6*f 5 + 4*f 6 + 2*f 7
  norm_num [Fin.sum_univ_eight, gap]
  ring

end Separation.Square.JumpWeights.GridTable
