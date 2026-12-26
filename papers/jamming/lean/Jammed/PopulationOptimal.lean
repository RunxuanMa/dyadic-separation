import Jammed.PopulationDiskRate

/-! # The maximal per-disk rate of the checkerboard family -/

noncomputable section
namespace Jammed.Population.Entropy
open Finset

def surplus (s : ℝ) := Real.log 2 + 3*pressure Gaps.weight (-s) - 39*s

theorem continuous_surplus : Continuous surplus := by
  have hc : Continuous (fun s => pressure Gaps.weight (-s)) := by
    refine Continuous.log (continuous_finset_sum _ fun i _ => ?_) ?_
    · exact Real.continuous_exp.comp (continuous_const.mul continuous_neg)
    · intro x
      exact (sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty).ne'
  exact (continuous_const.add (continuous_const.mul hc)).sub (continuous_const.mul continuous_id)

theorem pressure_mono : Monotone (pressure Gaps.weight) := by
  intro θ η h
  rcases eq_or_lt_of_le h with h' | h'
  · rw [h']
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (cavity_extremes.bounds θ).1.le
    (sub_nonneg.mpr h))) (cavity_extremes.tangent h'.ne).le

theorem surplus_anti : StrictAnti surplus := by
  intro η θ h
  unfold surplus
  linarith only [h,pressure_mono (neg_le_neg h.le)]

theorem root_exists : ∃! s : ℝ, surplus s = 0 := by
  let b := (Real.log 2 + 3*pressure Gaps.weight 0) / 39
  have hp := (pressure_lines 0).1
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < b := by unfold b; positivity
  have h₀ : 0 < surplus 0 := by
    rw [surplus,neg_zero]
    linarith only [hl,hp]
  have h₁ : surplus b ≤ 0 := by
    have hh := pressure_mono (neg_nonpos.mpr hb.le)
    have he : 39*b = Real.log 2 + 3*pressure Gaps.weight 0 := by unfold b; ring
    unfold surplus
    linarith only [hh,he]
  obtain ⟨s,_,hs⟩ := intermediate_value_Icc' hb.le continuous_surplus.continuousOn
    (show (0:ℝ) ∈ Set.Icc (surplus b) (surplus 0) from ⟨h₁,h₀.le⟩)
  exact ⟨s,hs,fun y hy => surplus_anti.injective (hy.trans hs.symm)⟩

theorem rate_upper {s x : ℝ} (hs : surplus s = 0) (hx : x ∈ Set.Icc (0:ℝ) 7) :
    diskRate x ≤ s := by
  have hu := (slot_bounds hx (-s)).2
  rw [diskRate,div_le_iff₀ (divisor_pos hx.1),divisor]
  unfold surplus at hs
  linarith only [hu,hs]

theorem rate_attained {s : ℝ} (hs : surplus s = 0) :
    ∃ x ∈ Set.Ioo (0:ℝ) 7, diskRate x = s := by
  let y : Set.Ioo (0:ℝ) ((7:ℕ):ℝ) := ⟨slope Gaps.weight (-s),cavity_extremes.bounds _⟩
  have he : cavity_extremes.tilt y = -s :=
    cavity_extremes.strictMono.injective (cavity_extremes.tilt_spec y)
  have hx : y.val ∈ Set.Ioo (0:ℝ) 7 := by simpa only [Nat.cast_ofNat] using y.property
  refine ⟨y.val,hx,?_⟩
  rw [diskRate,div_eq_iff (divisor_pos hx.1.le).ne',slot_interior y.property,Extremes.rate]
  change Real.log 2 + 3*(pressure Gaps.weight (cavity_extremes.tilt y)
    - y.val*cavity_extremes.tilt y) = s*divisor y.val
  rw [he,divisor]
  unfold surplus at hs
  linarith only [hs]

end Jammed.Population.Entropy
