import Orbit
import ScoreCover

/-! # Population and parity consequences of the score cover

The sole geometric hypothesis in §2 is eventual existence of the finite
windows from WholePeak §7. The orbit is Paper V's existing definition.
-/
noncomputable section
namespace Separation.Square.Jump.PellWindow
open InfiniteJumps ScoreCover Filter

theorem root_le (j : ℕ) : Real.sqrt (population j) ≤ 2 * (k j : ℝ) := by
  have hlo := lower j
  have hm : M j < 2*k j := by
    by_contra! h
    nlinarith [pell j, Nat.mul_le_mul h h]
  have hh : population j ≤ (2 * k j)^2 := by
    have hu := Nat.mul_le_mul (show M j+1 ≤ 2*k j by omega)
      (show k j+1 ≤ 2*k j by omega)
    rw [← population_exact] at hu
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast hh⟩

theorem residues (j : ℕ) :
    (M j % 8 = 3 ∧ k j % 8 = 4 ∧ j % 2 = 0) ∨
    (M j % 8 = 5 ∧ k j % 8 = 0 ∧ j % 2 = 1) := by
  induction j with
  | zero => decide
  | succ j ih => rw [M_step,k_step]; omega

theorem population_mod (j : ℕ) : population j % 4 = 2 + j % 2 := by
  have he : 2 * population j % 8 = ((M j+1)%8 * ((k j+1)%8))%8 := by
    rw [population_exact,← Nat.mul_mod]
  rcases residues j with h|h
  · rw [show (M j+1)%8 = 4 by omega, show (k j+1)%8 = 5 by omega] at he
    omega
  · rw [show (M j+1)%8 = 6 by omega, show (k j+1)%8 = 1 by omega] at he
    omega

theorem k_top : Tendsto k atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop b] with j hj
  have := lower j
  omega

/-- The analytic input, with one uniform jump cap C/k. -/
def Windows (C : ℝ) := ∀ᶠ j in atTop, Nonempty (Window (population j) (k j) C)

variable {C : ℝ}

theorem root_lower (hC : 0 < C) (hw : Windows C) :
    ∀ᶠ j in atTop, Real.sqrt (population j) / (200*C) < J (population j) := by
  filter_upwards [hw] with j hj
  obtain ⟨w⟩ := hj
  apply lt_of_le_of_lt _ (w.count_J hC)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (root_le j) hC.le]

theorem along_orbit (hC : 0 < C) (hw : Windows C) :
    Tendsto (fun j => J (population j)) atTop atTop :=
  ScoreCover.subsequence hC k_top hw

theorem both_residues (hC : 0 < C) (hw : Windows C) (b : ℕ) :
    (∃ n ≥ b, n%4 = 2 ∧ b < J n) ∧ (∃ n ≥ b, n%4 = 3 ∧ b < J n) := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 ((along_orbit hC hw).eventually (eventually_gt_atTop b))
  let i := 2*(j+b)
  refine ⟨⟨population i,?_,?_,hj i (by unfold i; omega)⟩,
    ⟨population (i+1),?_,?_,hj (i+1) (by unfold i; omega)⟩⟩
  · have := population_lower i
    unfold i at *
    omega
  · rw [population_mod]
    unfold i
    omega
  · have := population_lower (i+1)
    unfold i at *
    omega
  · rw [population_mod]
    unfold i
    omega

end Separation.Square.Jump.PellWindow
