import Plateau

/-! Homogeneous oblique bounds that retain strictness for arbitrarily small slack. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

lemma Challenger.fine_slope (h : Challenger p B f) (he : 0 < ε) (he' : ε ≤ 1)
    (hl : 200*B ≤ ε*P j) (m : ℤ) :
    losses p f (Y j*m) - ε*|losses p f (Y j*m)| < (P j:ℝ)*density p f m := by
  have hp := real_period j
  let x := density p f m
  let g := losses p f (Y j*m)
  let c := slantCoeff p x (win p f (Y j*m))
  have hh : g < ((P j:ℝ)+c)*x := h.oblique m
  have hc : |c| ≤ 100*B := h.coefficient_bound m
  have hc' : 0 < (P j:ℝ)+c := by
    linarith [abs_le.mp hc,mul_le_mul_of_nonneg_right he' hp.le]
  have ha : c ≤ ε*((P j:ℝ)+c) := by
    linarith [abs_le.mp hc,mul_le_mul_of_nonneg_left (abs_le.mp hc).1 he.le,
      mul_le_mul_of_nonneg_right he' h.posB.le]
  have hb : -c ≤ ε*((P j:ℝ)+c) := by
    linarith [abs_le.mp hc,mul_le_mul_of_nonneg_left (abs_le.mp hc).1 he.le,
      mul_le_mul_of_nonneg_right he' h.posB.le]
  change g-ε*|g| < (P j:ℝ)*x
  apply lt_of_mul_lt_mul_left _ hc'.le
  have hd : c*g ≤ ε*((P j:ℝ)+c)*|g| := by
    rcases le_total 0 g with h₁|h₁
    · rw [abs_of_nonneg h₁]; exact mul_le_mul_of_nonneg_right ha h₁
    rw [abs_of_nonpos h₁]; linarith [mul_le_mul_of_nonneg_right hb (neg_nonneg.mpr h₁)]
  linarith [mul_lt_mul_of_pos_left hh hp]

lemma lossFall_per (p : Params j) (hf : Cyclic (P j) f) : Cyclic (P j) (lossFall p f) := by
  intro i l hi; unfold lossFall; rw [hf.losses p _ _ hi]

lemma Challenger.fine_floor (h : Challenger p B f) (hl : 200*B ≤ (P j:ℝ)) (m : ℤ) :
    (P j:ℝ)*dFall p f m ≤ 2*lossFall p f (Y j*m) := by
  have hh := h.fine_slope (by norm_num : (0:ℝ)<1) le_rfl (by simpa) m
  rw [abs_deficit] at hh
  rw [dFall,deficit,mul_max_of_nonneg _ _ (real_period j).le,mul_neg,mul_zero,lossFall]
  exact max_le (by linarith) (by linarith [deficit_nn (losses p f (Y j*m))])

lemma Challenger.fine_total (h : Challenger p B f) (hl : 200*B ≤ (P j:ℝ)) :
    (P j:ℝ)*phaseMass j (dFall p f) ≤ 2*phaseMass j (lossFall p f) := by
  have hh := sum_le_sum (s := residues (P j)) (fun i _ => h.fine_floor hl i)
  rw [← mul_sum,← mul_sum,sum_conjugate (lossFall_per p h.per)] at hh
  exact hh

end Separation.Square.InfiniteJumps.Grid
