import Jammed.Population
import Jammed.PopulationSymmetry
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Exponential multiplicity after quotienting by the square

The hypotheses use a family indexed by binary strings. The output is a
finite subset of actual unlabeled configurations, in distinct square
symmetry classes. No assumption is made on stabilizers.
-/

noncomputable section
namespace Jammed.Population
open Filter

/-- Arithmetic conversion of a binary lower bound with the full factor
eight divided out. The rate only depends on the linear lower bound. -/
theorem exponential {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ b k : ℕ, c * (n:ℝ) ≤ b → 2^b ≤ 8*k →
      Real.exp (c * Real.log 2 / 2 * n) ≤ k := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrate : 0 < c * Real.log 2 / 2 := by positivity
  filter_upwards [eventually_slack hrate (Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num)) 0]
    with n hn
  intro b k hb hk
  have hl := mul_le_mul_of_nonneg_right hb hlog.le
  have he : c * Real.log 2 / 2 * n ≤ (b:ℝ) * Real.log 2 - Real.log 8 := by
    linarith only [hl, hn]
  refine (Real.exp_le_exp.mpr he).trans ?_
  rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2),
    Real.exp_log (by norm_num : (0:ℝ) < 8)]
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 8)).mpr (by exact_mod_cast hk)

/-- Uniform representative bound for arbitrary families of such injections. -/
theorem exponential_representatives {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℕ, c * (n:ℝ) ≤ b →
      ∀ (W : ℝ) (f : (Fin b → Bool) → Finset (ℝ × ℝ)), Function.Injective f →
        ∃ S : Finset (Finset (ℝ × ℝ)), (∀ X ∈ S, ∃ t, f t = X) ∧
          (∀ X ∈ S, ∀ Y ∈ S, Equivalent W X Y → X = Y) ∧
          Real.exp (c * Real.log 2 / 2 * n) ≤ S.card := by
  filter_upwards [exponential hc] with n hn
  intro b hb W f hf
  obtain ⟨S, hs, he, hk⟩ := representatives W f hf
  exact ⟨S, hs, he, hn b _ hb hk⟩

end Jammed.Population
