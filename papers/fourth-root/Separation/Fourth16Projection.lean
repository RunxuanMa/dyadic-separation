import Separation.Fourth16Scale

/-! # Exact projection of the admissible jets onto the first variation

The projected jet set is a closed ray. Its ordinary-spacing costs coincide
as a set with the image of the two-scalar optimization problem.
-/
noncomputable section
namespace Separation.Fourth.Example16
open Geometry Distance FourthMin
set_option maxRecDepth 8192

theorem jet_projection (u : Motion) :
    jetAt inward offset (level data) X u ↔ ∃ t : ℝ, tOpt ≤ t ∧ u = t • move data.u := by
  rw [jet_form]
  constructor
  · rintro ⟨v,w,h⟩
    obtain ⟨t,ht,rfl⟩ := head_eq h.h0
    exact ⟨t,first_lower ht h,rfl⟩
  rintro ⟨t,ht,rfl⟩
  refine ⟨_,_,scale_adm checked.first_motion (t_pos.le.trans ht),
    trial.h1,trial.h2,?_,trial.second⟩
  intro i j he hn hf
  have h := trial.first i j he hn hf
  rw [flex_sq he hn] at h ⊢
  exact h.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t_pos.le ht 2) (show (0:ℝ) ≤ 2 by norm_num)) _)

lemma admissible_above {t : ℝ} (ht : t16 ≤ t) : t ∈ admissible16 := by
  obtain ⟨h,q,hq,h1,h2⟩ := min16.1
  exact ⟨h.trans ht,q,hq,h1,h2.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h ht 2) (by norm_num))⟩

theorem cost_projection :
    {z | ∃ u, jetAt inward offset (level data) X u ∧
      -gradient T X u * (2*spacing)^(1/4:ℝ) = z} = scale price spacing⁻¹ '' admissible16 := by
  have hp := price_pos
  have hs := spacing_pos
  have hD : 0 < spacing⁻¹ ^ (3/4:ℝ) := by positivity
  have hC : 0 < (2*spacing)^(1/4:ℝ) := by positivity
  ext z
  constructor
  · rintro ⟨u,hu,hz⟩
    have hb : coefficient ≤ z := hz ▸ mul_le_mul_of_nonneg_right
      (attained_cost.2 ⟨u,hu,rfl⟩) hC.le
    rw [coefficient_eq_scale,scale] at hb
    refine ⟨z * (spacing⁻¹ ^ (3/4:ℝ)) / price,admissible_above ?_,?_⟩
    · rw [le_div_iff₀ hp,mul_comm t16]
      exact (div_le_iff₀ hD).mp hb
    unfold scale
    field_simp
  intro hz
  have hb := reduced_minimum.2 hz
  unfold coefficient at hb
  let t := z / (2*spacing)^(1/4:ℝ) / price
  have ht : tOpt ≤ t := by
    unfold t
    rw [le_div_iff₀ hp,le_div_iff₀ hC]
    exact hb
  refine ⟨_,(jet_projection _).mpr ⟨t,ht,rfl⟩,?_⟩
  rw [map_smul,smul_eq_mul,← mul_neg]
  change t * price * _ = z
  unfold t
  field_simp

end Separation.Fourth.Example16
end
