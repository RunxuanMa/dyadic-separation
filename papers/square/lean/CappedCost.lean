import CutSum

/-! Truncating the discrete cost above gives a global minorant with arbitrarily small unit increments. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}
variable {R n : ℤ} {C : ℝ}

def cappedCost (p : Params j) (C : ℝ) (i : ℤ) := min (aboveMin p i) C

lemma capped_per (p : Params j) (C : ℝ) : Cyclic (P j) (cappedCost p C) := by
  intro i l hi
  unfold cappedCost; rw [aboveMin_cyclic p _ _ hi]

lemma capped_nn (p : Params j) (hc : 0 ≤ C) (i : ℤ) : 0 ≤ cappedCost p C i :=
  le_min (aboveMin_nn _ _) hc

theorem capped_small (C : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (i : ℤ), |cappedCost p C (i-1) - cappedCost p C i| ≤ ε := by
  filter_upwards [min_flat (C+3200) he,eventually_ge_atTop 3] with j hh hj
  intro p i
  have hd : |aboveMin p i - aboveMin p (i-1)| ≤ 3200 := by
    unfold aboveMin; rw [sub_sub_sub_cancel_right]; exact cost_step_bound hj p i
  unfold cappedCost; rw [abs_le]
  by_cases hx : C ≤ aboveMin p i ∧ C ≤ aboveMin p (i-1)
  · rw [min_eq_right hx.1,min_eq_right hx.2]; constructor <;> linarith
  have h₁ := hh p i (i-1) (by by_contra h; apply hx; constructor <;> linarith [abs_le.mp hd])
  have h₂ := hh p (i-1) i (by by_contra h; apply hx; constructor <;> linarith [abs_le.mp hd])
  rw [show i-1-i=(-1:ℤ) by ring,Int.cast_neg,Int.cast_one,abs_neg,abs_one] at h₁
  rw [show i-(i-1)=(1:ℤ) by ring,Int.cast_one,abs_one] at h₂
  simp only [min_def]; split_ifs <;> constructor <;> linarith

lemma FourCuts.cap_error (hc : FourCuts p f b s R) (ha : 0 ≤ C)
    (ht : ∀ i, aboveMin p i ≤ ε*P j) (he : 0 < ε) :
    ∑ i ∈ residues (P j), density p f i * cappedCost p C i ≤ expense p f + ε*R := by
  have hp := real_period j
  have hh (i : ℤ) : density p f i*cappedCost p C i ≤ density p f i*aboveMin p i+
      ε*(P j:ℝ)*dFall p f i := by
    have h₁ : aboveMin p i-cappedCost p C i ≤ ε*P j := by linarith [ht i,capped_nn p ha i]
    have h₂ : cappedCost p C i ≤ aboveMin p i := min_le_left _ _
    unfold dFall
    linarith [mul_le_mul (minus_deficit (density p f i)) h₁ (sub_nonneg.mpr h₂)
      (deficit_nn (density p f i))]
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_add_distrib,← mul_sum,mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hc.negative he.le)

end Separation.Square.InfiniteJumps.Grid
