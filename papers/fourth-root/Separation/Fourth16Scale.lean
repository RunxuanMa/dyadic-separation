import Separation.Fourth16Jet
import Separation.FourthMin

/-! # Agreement of the full sixteen-site coefficient with the reduced formula -/
noncomputable section
namespace Separation.Fourth.Example16
open Geometry Distance FourthMin
set_option maxRecDepth 8192

lemma ell_eq : ell = 6 + 2 * Real.sqrt 3 := by
  change val (6,2) = _
  norm_num [val]

lemma tOpt_fourth : tOpt^4 = 9 / (40 * ell) := by
  have hq : qOpt^2 = ell / 640 := by rw [q_sq,ell_eq]; ring
  rw [show tOpt^4 = (tOpt^2)^2 by ring,t_sq,div_pow,mul_pow,hq]
  have he := ell_pos.ne'
  field_simp
  ring

theorem coefficient_fourth : coefficient^4 = price^4 * (9*spacing/(20*ell)) := by
  have hs := spacing_pos
  rw [coefficient,mul_pow,mul_pow,tOpt_fourth,← Real.rpow_mul_natCast (by positivity),
      show (1/4:ℝ)*(↑(4:ℕ):ℝ)=1 by norm_num,Real.rpow_one]
  ring

theorem coefficient_eq_scale : coefficient = scale price spacing⁻¹ t16 := by
  have hs := spacing_pos
  have he := ell_pos
  apply (pow_left_inj₀ coefficient_pos.le (scaled16 price_pos (inv_pos.mpr hs)).1.le
    (by decide : (4:ℕ) ≠ 0)).mp
  have ht : t16^4 = 9 * (ell/5) / 32 := by rw [ell_eq,t16_power]
  have h2 : spacing^2 = 8 / ell^2 := squared
  rw [coefficient_fourth,scale,div_pow,mul_pow,ht,← Real.rpow_mul_natCast (by positivity),
      show (3/4:ℝ)*(↑(4:ℕ):ℝ)=(↑(3:ℕ):ℝ) by norm_num,Real.rpow_natCast,inv_pow,
      div_inv_eq_mul,show spacing^3 = spacing^2*spacing by ring,h2]
  field_simp
  ring

theorem reduced_minimum :
    IsLeast (scale price spacing⁻¹ '' admissible16) coefficient := by
  rw [coefficient_eq_scale]
  exact (scaled16 price_pos (inv_pos.mpr spacing_pos)).2

end Separation.Fourth.Example16
end
