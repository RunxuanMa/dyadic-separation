import Challenger

/-! Pointwise estimates for the signed density and the centered windows. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B : ℝ}

lemma Cyclic.diff (h : Cyclic (P j) f) (r : ℤ) : Cyclic (P j) (fun i => f (i+r)-f i) := by
  intro i l hi
  dsimp; rw [h _ _ hi,h (i+r) (l+r) (by rwa [add_sub_add_right_eq_sub])]

lemma Cyclic.dens (h : Cyclic (P j) f) (p : Params j) : Cyclic (P j) (density p f) := by
  intro i l hi
  unfold density; rw [h _ _ hi,h (i+1) (l+1) (by rwa [add_sub_add_right_eq_sub])]

lemma Cyclic.win (h : Cyclic (P j) f) (p : Params j) : Cyclic (P j) (Grid.win p f) := by
  intro i l hi
  unfold Grid.win inc
  rw [h _ _ hi,h (i+Y j) (l+Y j) (by rwa [add_sub_add_right_eq_sub])]

lemma Cyclic.losses (h : Cyclic (P j) f) (p : Params j) : Cyclic (P j) (Grid.losses p f) := by
  intro i l hi
  unfold Grid.losses
  rw [h.win p _ _ hi]

lemma low_y (hj : 3 ≤ j) (p : Params j) : -2 ≤ low j p.A (Y j) ∧ low j p.A (Y j) ≤ 0 := by
  have hh := low_range hj p.amp.1 p.amp.2
  have he : low j p.A (Y j) = low j p.A (X j) - drift j p.A := by
    rw [← diag_step]
    unfold low drift; rw [Int.cast_add,Int.cast_one]; ring
  rw [he]; constructor <;> linarith [drift_range hj p.amp.1 p.amp.2]

namespace Challenger
variable (h : Challenger p B f)
include h

lemma posB : 0 < B := by linarith [h.large]

lemma d_bound (m : ℤ) : |density p f m| ≤ 3*B := by
  have ht := drift_range h.size p.amp.1 p.amp.2
  unfold drift at ht
  simp only [density,abs_le]
  constructor <;> linarith [abs_le.mp (h.bound (m+1)),abs_le.mp (h.bound m),h.large]

lemma w_bound (m : ℤ) : |win p f m| ≤ 3*B := by
  rw [win,inc,abs_le]
  constructor <;> linarith [abs_le.mp (h.bound (m+Y j)),abs_le.mp (h.bound m),
    h.large,low_y h.size p]

lemma long_bound (m : ℤ) : |longWin p f m| ≤ 3*B := by
  rw [longWin,inc,abs_le]
  constructor <;> linarith [abs_le.mp (h.bound (m+X j)),abs_le.mp (h.bound m),
    h.large,low_range h.size p.amp.1 p.amp.2]

lemma loss_bound (m : ℤ) : |losses p f m| ≤ 100*B^2 := by
  have ht : |theta p| ≤ 6 := by rw [abs_le]; constructor <;> linarith [theta_range h.size p]
  have hv : |p.A-win p f m| ≤ 4*B := by
    rw [abs_le]; constructor <;> linarith [abs_le.mp (h.w_bound m),p.amp,h.large]
  rw [losses,penalty,abs_mul,abs_mul]
  have hb := h.posB
  exact (mul_le_mul (mul_le_mul ht (h.w_bound m) (abs_nonneg _) (by norm_num))
    hv (abs_nonneg _) (by positivity)).trans (by nlinarith [sq_nonneg B])

lemma coefficient_bound (m : ℤ) :
    |slantCoeff p (density p f m) (win p f (Y j*m))| ≤ 100*B := by
  have h₁ := abs_le.mp (h.d_bound m)
  have h₂ := abs_le.mp (h.w_bound (Y j*m))
  have h₃ := drift_range h.size p.amp.1 p.amp.2
  have h₄ := low_y h.size p
  have hb := h.large
  have h₅ := theta_range h.size p
  have h₆ := abs_le.mp (eta_range h.size p)
  have ht := tilt_bounds p.tilt
  have hv : |theta p*(2*drift j p.A+density p f m)| ≤ 24*B := by
    rw [abs_mul]
    exact (mul_le_mul (show |theta p| ≤ 6 by rw [abs_le]; constructor <;> linarith)
      (show |2*drift j p.A+density p f m| ≤ 4*B by rw [abs_le]; constructor <;> linarith)
      (abs_nonneg _) (by norm_num)).trans (by linarith)
  have hu : |2*eta p*(low j p.A (Y j)+win p f (Y j*m))| ≤ 40*B := by
    rw [abs_mul]
    exact (mul_le_mul (show |2*eta p| ≤ 10 by rw [abs_le]; constructor <;> linarith)
      (show |low j p.A (Y j)+win p f (Y j*m)| ≤ 4*B by rw [abs_le]; constructor <;> linarith)
      (abs_nonneg _) (by norm_num)).trans (by linarith)
  rw [slantCoeff,abs_le]
  constructor <;> linarith [abs_le.mp hv,abs_le.mp hu]

end Challenger

namespace Challenger
variable (h : Challenger p B f)
include h

lemma scaled_slant (m : ℤ) :
    losses p f (Y j*m) ≤ (P j:ℝ)*density p f m + 100*B*|density p f m| := by
  have hh := (le_abs_self (slantCoeff p (density p f m) (win p f (Y j*m))*density p f m))
  rw [abs_mul] at hh
  linarith [h.oblique m,mul_le_mul_of_nonneg_right (h.coefficient_bound m)
    (abs_nonneg (density p f m))]

lemma d_floor (m : ℤ) : -(400*B^2) ≤ (P j:ℝ)*density p f m := by
  linarith [h.scaled_slant m,(abs_le.mp (h.loss_bound (Y j*m))).1,
    mul_le_mul_of_nonneg_left (h.d_bound m) h.posB.le]

lemma d_total : ∑ i ∈ residues (P j), |density p f i| ≤ 1000*B^2 := by
  have hp : (0:ℝ) < P j := by exact_mod_cast p_pos j
  have he (i : ℤ) : (P j:ℝ)*|density p f i| ≤ (P j:ℝ)*density p f i+800*B^2 := by
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,abs_le]
    constructor <;> linarith [h.d_floor i,sq_nonneg B]
  have hh := sum_le_sum (s := residues (P j)) (fun i _ => he i)
  rw [sum_add_distrib,← mul_sum,← mul_sum,density_sum h.size p h.per,
    sum_const,nsmul_eq_mul,res_card (p_pos j)] at hh
  apply le_of_mul_le_mul_left _ hp
  apply hh.trans
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [p.amp.2,h.large]) hp.le

lemma row_floor (m : ℤ) (hm : CleanRow j m) :
    -(500*B^2) ≤ (P j:ℝ)*(longWin p f m+longWin p f (Y j*m)) := by
  let x := longWin p f m
  let y := longWin p f (Y j*m)
  have hb := h.large
  have hx := abs_le.mp (h.long_bound m)
  have hy := abs_le.mp (h.long_bound (Y j*m))
  have hc : 0 ≤ C j ∧ C j ≤ 5 := by constructor <;> linarith [C_range h.size]
  have hs := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1) |>.mpr (p.bRange h.size).2.2
  rw [sq_abs,one_pow] at hs
  have h₁ : (x+y)^2 ≤ (6*B)^2 := by unfold x y; rw [sq_le_sq]; rw [abs_of_pos (by linarith : 0 < 6*B),abs_le]; constructor <;> linarith
  have h₂ : (x-y)^2 ≤ (6*B)^2 := by unfold x y; rw [sq_le_sq]; rw [abs_of_pos (by linarith : 0 < 6*B),abs_le]; constructor <;> linarith
  have h₃ : (x+y)^2+slope j p.t^2*(x-y)^2 ≤ 72*B^2 := by
    linarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (x-y))]
  have h₄ := mul_le_mul hc.2 h₃ (by positivity) (by norm_num)
  have hh := h.horizontal m hm
  change 0 < ((P j:ℝ)+4*C j*low j p.A (X j))*(x+y)+_ at hh
  change -(500*B^2) ≤ (P j:ℝ)*(x+y)
  have h₅ : -40 ≤ 4*C j*low j p.A (X j) ∧ 4*C j*low j p.A (X j) ≤ 0 := by
    constructor <;> nlinarith [low_range h.size p.amp.1 p.amp.2]
  have h₆ : -(6*B) ≤ x+y := by unfold x y; linarith
  by_cases hz : 0 ≤ x+y
  · exact le_trans (by nlinarith : -(500*B^2) ≤ 0)
      (mul_nonneg (by exact_mod_cast (p_pos j).le : (0:ℝ) ≤ P j) hz)
  have h₇ := mul_le_mul (neg_le_neg h₅.1) (neg_le_neg h₆) (by linarith : 0 ≤ -(x+y))
    (by norm_num)
  nlinarith [sq_nonneg B]
end Challenger

end Separation.Square.InfiniteJumps.Grid
