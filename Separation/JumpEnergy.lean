import Separation.JumpEnergyLine
import Separation.JumpEnergyShifts

/-! # Local signed distance energy bound on the plane

For weights of either sign supported in a disk of radius `R`, the energy is at
most `2*R` times squared total mass. The finite proof uses projection onto two
perpendicular axes and commuting rotations. It does not require integration.
-/

noncomputable section
namespace Separation.Square.JumpEnergy
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

private theorem complex_bound (w : ι → ℝ) (z : ι → ℂ) {R : ℝ} (hR : 0 ≤ R)
    (hz : ∀ i, ‖z i‖ ≤ R) :
    ∑ i, ∑ j, w i * w j * ‖z i - z j‖ ≤ 2*R * (∑ i, w i)^2 := by
  let c (p : ι × ι) := w p.1 * w p.2
  let v (p : ι × ι) := z p.1 - z p.2
  rw [← Fintype.sum_prod_type (fun p : ι × ι => c p * ‖v p‖)]
  apply rotation_bound c v (by positivity)
  intro u hu
  have hu' (i : ι) : ‖u*z i‖ ≤ R := by rw [norm_mul, hu, one_mul]; exact hz i
  have hre := line_bound (x := fun i => (u*z i).re) w (neg_le_self hR)
    (fun i => abs_le.mp ((Complex.abs_re_le_norm _).trans (hu' i)))
  have him := line_bound (x := fun i => (u*z i).im) w (neg_le_self hR)
    (fun i => abs_le.mp ((Complex.abs_im_le_norm _).trans (hu' i)))
  rw [Fintype.sum_prod_type]
  simp only [c, v, mul_sub, Complex.sub_re, Complex.sub_im, mul_add, sum_add_distrib]
  linarith only [hre, him]

private def coordinate (v : Plane) : ℂ := ⟨v 0, v 1⟩

private lemma coordinate_norm (x : Plane) : ‖coordinate x‖ = ‖x‖ := by
  rw [Complex.norm_def, Complex.normSq_apply]
  change Real.sqrt (x 0 * x 0 + x 1 * x 1) = ‖x‖
  rw [← sq, ← sq, ← norm_eq, Real.sqrt_sq (norm_nonneg _)]

/-- A local bound involving signed mass, not total variation. At zero mass
this gives the negative-type inequality for Euclidean distance. -/
theorem local_bound {X : ι → Plane} {w : ι → ℝ} {o : Plane} {R : ℝ}
    (hR : 0 ≤ R) (hl : ∀ i, w i ≠ 0 → ‖X i - o‖ ≤ R) :
    energy X w ≤ 2*R * (∑ i, w i)^2 := by
  let z (i : ι) := if w i = 0 then (0:ℂ) else coordinate (X i-o)
  have hz (i : ι) : ‖z i‖ ≤ R := by
    by_cases hi : w i = 0
    · simpa [z, hi] using hR
    simpa [z, hi, coordinate_norm] using hl i hi
  refine le_trans ?_ (complex_bound w z hR hz)
  apply le_of_eq
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  by_cases hj : w j = 0
  · simp [hj]
  have he : z i-z j = coordinate (X i-X j) := by
    simp only [z, if_neg hi, if_neg hj]
    change coordinate (X i-o-(X j-o)) = _
    rw [sub_sub_sub_cancel_right]
  rw [he, coordinate_norm]

end Separation.Square.JumpEnergy
