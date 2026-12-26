import Jammed.PopulationOptimal

/-! # A rational enclosure for the exponential base -/

noncomputable section
namespace Jammed.Population.Entropy
open Finset

def letters (u : ℝ) : ℝ := 1 + 40*u^4 + 93*u^5 + 38*u^6 + 2*u^7

theorem partition_value (θ : ℝ) : Real.exp (pressure Gaps.weight θ) = letters (Real.exp θ) := by
  have hp : 0 < ∑ a, Real.exp ((Gaps.weight a:ℝ)*θ) := sum_pos
    (fun _ _ => Real.exp_pos _) univ_nonempty
  rw [pressure,Real.exp_log hp]
  simp only [Real.exp_nat_mul]
  simp [letters,Fintype.sum_sum_type,Gaps.weight,nsmul_eq_mul,Gaps.card_three,
    Gaps.card_four,Gaps.card_five,Gaps.card_six]
  ring

theorem surplus_exp (s : ℝ) :
    Real.exp (surplus s) = 2*(letters ((Real.exp s)⁻¹))^3 / (Real.exp s)^39 := by
  have h₃ : Real.exp (3*pressure Gaps.weight (-s)) = Real.exp (pressure Gaps.weight (-s))^3 :=
    by simpa using Real.exp_nat_mul (pressure Gaps.weight (-s)) 3
  have h₄ : Real.exp (39*s) = Real.exp s ^ 39 := by simpa using Real.exp_nat_mul s 39
  rw [surplus,Real.exp_sub,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2),
    h₃,h₄,partition_value,Real.exp_neg]

theorem root_equation {s : ℝ} (hs : surplus s = 0) :
    (Real.exp s)^39 = 2*(letters ((Real.exp s)⁻¹))^3 := by
  have he := surplus_exp s
  rw [hs,Real.exp_zero] at he
  simpa only [one_mul] using ((div_eq_iff (by positivity)).mp he.symm).symm

theorem root_bracket {s : ℝ} (hs : surplus s = 0) :
    135199237/100000000 < Real.exp s ∧ Real.exp s < 135199238/100000000 := by
  constructor
  · let a : ℝ := 135199237/100000000
    have ha : 0 < a := by unfold a; norm_num
    have hf : 0 < surplus (Real.log a) := by
      rw [← Real.exp_lt_exp,Real.exp_zero,surplus_exp,Real.exp_log ha]
      norm_num [letters,a]
    apply (Real.log_lt_iff_lt_exp ha).mp
    exact lt_of_not_ge fun h => (not_lt_of_ge (surplus_anti.antitone h)) (hs.symm ▸ hf)
  · let b : ℝ := 135199238/100000000
    have hb : 0 < b := by unfold b; norm_num
    have hf : surplus (Real.log b) < 0 := by
      rw [← Real.exp_lt_exp,Real.exp_zero,surplus_exp,Real.exp_log hb]
      norm_num [letters,b]
    apply (Real.lt_log_iff_exp_lt hb).mp
    exact lt_of_not_ge fun h => (not_lt_of_ge (surplus_anti.antitone h)) (hs.symm ▸ hf)

end Jammed.Population.Entropy
