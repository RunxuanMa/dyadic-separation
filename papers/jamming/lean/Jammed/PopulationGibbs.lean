import Jammed.PopulationMoments

/-! # Exponential tilt on a finite weighted alphabet -/

noncomputable section
namespace Jammed.Population.Entropy
open Finset Slots

variable {α : Type*} [Fintype α] (w : α → ℕ) (θ : ℝ)

def pressure := Real.log (∑ a, Real.exp ((w a:ℝ)*θ))
def gibbs (a : α) := Real.exp ((w a:ℝ)*θ - pressure w θ)
def slope := mean w (gibbs w θ)
def spread := variance w (gibbs w θ)
def entropy := pressure w θ - slope w θ * θ

theorem gibbs_pos (a : α) : 0 < gibbs w θ a := Real.exp_pos _
theorem gibbs_nonneg (a : α) : 0 ≤ gibbs w θ a := (gibbs_pos w θ a).le
theorem spread_nonneg : 0 ≤ spread w θ := variance_nonneg w _ (gibbs_nonneg w θ)

theorem word_mass {n : ℕ} (f : Fin n → α) :
    mass (gibbs w θ) f = Real.exp ((score w f:ℝ)*θ - n * pressure w θ) := by
  unfold mass gibbs score
  rw [← Real.exp_sum,sum_sub_distrib,← sum_mul,sum_const,card_fin,nsmul_eq_mul,Nat.cast_sum]

variable [Nonempty α]

theorem gibbs_sum : ∑ a, gibbs w θ a = 1 := by
  have hp : 0 < ∑ a, Real.exp ((w a:ℝ)*θ) := sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
  simp only [gibbs,pressure,Real.exp_sub,Real.exp_log hp,div_eq_mul_inv,← sum_mul,mul_inv_cancel₀ hp.ne']

theorem coefficient_upper (n k : ℕ) :
    (((inventory w)^n).coeff k : ℝ) ≤ Real.exp (n * pressure w θ - k * θ) := by
  let S := (univ : Finset (Fin n → α)).filter (fun f => k = score w f)
  have hc : S.card = ((inventory w)^n).coeff k := by
    rw [← card_word]
    unfold Word
    rw [Fintype.card_subtype]
    rfl
  have hs : (S.card:ℝ) * Real.exp (k * θ - n * pressure w θ) ≤ 1 := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (b := ∑ f ∈ S, mass (gibbs w θ) f) (sum_le_sum fun f hf => ?_) ?_
    · rw [word_mass w θ f,← (mem_filter.mp hf).2]
    · rw [← mass_sum _ (gibbs_sum w θ) n]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => mass_nonneg _ (gibbs_nonneg w θ) _)
  rw [hc,← neg_sub,Real.exp_neg,← div_eq_mul_inv] at hs
  exact (div_le_one (Real.exp_pos _)).mp hs

end Jammed.Population.Entropy
