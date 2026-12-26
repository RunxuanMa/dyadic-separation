import Separation.JumpConcavity

/-! # A strict sign certificate for the square's endpoint constants -/

noncomputable section
namespace Separation.Square.JumpConcavity
open Set

/-- Closed-form expression for the mean distance of two uniform points in the square. -/
def pairConstant : ℝ := (2 + Real.sqrt 2 + 5*Real.log (1 + Real.sqrt 2)) / 15

/-- Closed-form expression for the mean distance to the center of the square. -/
def centerConstant : ℝ := (Real.sqrt 2 + Real.log (1 + Real.sqrt 2)) / 6

/-- A rational upper bound from exponentiating a linear minorant six times. -/
lemma log_bound : Real.log (1 + Real.sqrt 2) < 24/25 := by
  apply (Real.log_lt_iff_lt_exp (by positivity)).mpr
  have rt : Real.sqrt 2 < 71/50 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  calc
    1 + Real.sqrt 2 < (4/25 + 1 : ℝ)^6 := by linarith
    _ ≤ Real.exp (4/25)^6 := pow_le_pow_left₀ (by norm_num) (Real.add_one_le_exp _) 6
    _ = Real.exp (24/25) := by rw [← Real.exp_nat_mul]; norm_num

theorem square_sign : 20*pairConstant - 28*centerConstant + 8*(1/100) < 0 := by
  have rt : (7:ℝ)/5 < Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  unfold pairConstant centerConstant
  linarith only [log_bound, rt]

end Separation.Square.JumpConcavity
