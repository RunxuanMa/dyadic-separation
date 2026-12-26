import Separation.JumpGridError
import Separation.JumpFill

/-! # Passing a lower midpoint estimate to the normalized energy

For the normalized energy the left value already dominates the central
value by rescaling. This leaves the second difference of the fourth power,
whose size is quadratic in the window width.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpWeights

private lemma normalize_aux {s w C x y z : ℝ}
    (hw : 0 < w) (hl : 1/2 ≤ s-w) (hr : s+w ≤ 1)
    (h : 2*(x*s^4) ≤ y*(s-w)^4 + z*(s+w)^4 + C*w^2)
    (hC : 0 ≤ C) (hxy : x ≤ y) (hx : x ≤ 2) :
    2*x ≤ y + z + (16*C+1000000)*w^2 := by
  have hs : 0 < s := by linarith
  have hsw : 1/2 ≤ s+w := by linarith
  have hs' : s^2 ≤ 1 := pow_le_one₀ hs.le (by linarith)
  have hw' : w^2 ≤ 1 := pow_le_one₀ hw.le (by linarith)
  have hd : (s-w)^4 ≤ (s+w)^4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have ha := mul_le_mul_of_nonneg_right hxy (sub_nonneg.mpr hd)
  have hb := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ 12*s^2*w^2 + 2*w^4 by positivity)
  have hc : 2*(12*s^2*w^2 + 2*w^4) ≤ 28*w^2 := by
    linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg w),
      mul_le_mul_of_nonneg_right hw' (sq_nonneg w)]
  have he : (C+28)*w^2 ≤ (16*C+1000000)*w^2*(s+w)^4 := by
    have hp := pow_le_pow_left₀ (by norm_num) hsw 4
    linarith only [mul_le_mul_of_nonneg_left hp
      (show 0 ≤ (16*C+1000000)*w^2 by positivity),sq_nonneg w]
  apply le_of_mul_le_mul_right _ (show 0 < (s+w)^4 by positivity)
  linarith only [ha,hb,hc,he,h]

theorem normalize_lower {n : ℕ} {s w C : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hl : 1/2 ≤ s-w) (hr : s+w ≤ 1)
    (h : 2*benchmark n (s^2) ≤ benchmark n ((s-w)^2) + benchmark n ((s+w)^2) + C*w^2)
    (hC : 0 ≤ C) :
    2*(benchmark n (s^2)/s^4) ≤ benchmark n ((s-w)^2)/(s-w)^4 +
      benchmark n ((s+w)^2)/(s+w)^4 + (16*C+1000000)*w^2 := by
  have hs : 0 < s := by linarith
  have hl' : 0 < s-w := by linarith
  have hs' : s^2 ≤ 1 := pow_le_one₀ hs.le (by linarith)
  have h8 : 0 < 8*n := by omega
  refine normalize_aux hw hl hr ?_ hC ?_ ?_
  · rwa [div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity),
      div_mul_cancel₀ _ (by positivity)]
  · have ha := normalized_antitone (grid (8*n)) (prob_nonneg _) (sum_prob h8)
      (pow_pos hl' 2) (pow_le_pow_left₀ hl'.le (by linarith) 2) hs'
    rw [← pow_mul,← pow_mul] at ha
    exact ha
  apply (div_le_iff₀ (by positivity)).mpr
  have ha := optimum_le_square (prob_nonneg _) (sum_prob h8) grid_inside
    (show s^2 ∈ Set.Icc (0:ℝ) 1 from ⟨sq_nonneg s,hs'⟩)
  rw [← pow_mul] at ha
  exact ha

end Separation.Square.Jump
