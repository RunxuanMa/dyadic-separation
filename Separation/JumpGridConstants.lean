import Separation.JumpGridMomentPair
import Separation.JumpGridTableReal

/-! # Transfer a coarse distance certificate to every refinement -/
noncomputable section
namespace Separation.Square.JumpWeights.GridMoment
open Finset JumpEnergy
variable {k : ℕ}

theorem sum_refine (f : Cell (8*k) → ℝ) :
    ∑ x, f x = ∑ i : Cell 8, ∑ u : Cell k, f (refineCell k (i,u)) := by
  rw [← (refineCell k).sum_comp f, Fintype.sum_prod_type]

theorem sum_refine_pair (f : Cell (8*k) → Cell (8*k) → ℝ) :
    ∑ x, ∑ y, f x y =
      ∑ i : Cell 8, ∑ j : Cell 8, ∑ u : Cell k, ∑ v : Cell k,
        f (refineCell k (i,u)) (refineCell k (j,v)) := by
  rw [sum_refine]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset (Cell 8))) (t := (univ : Finset (Cell k)))]
  exact sum_congr rfl fun u _ => sum_refine _

theorem center_refine (hk : 0 < k)
    (hu : 64*(38/100:ℝ) ≤ ∑ i : Cell 8, ‖center-grid 8 i‖) :
    38/100 ≤ centerMean (8*k) := by
  unfold centerMean
  simp_rw [prob_cell]
  rw [← mul_sum, le_inv_mul_iff₀ (by positivity), sum_refine]
  have h := mul_le_mul_of_nonneg_left hu (sq_nonneg (k:ℝ))
  rw [mul_sum] at h
  have h' := h.trans (sum_le_sum (fun i _ => center_block hk i))
  push_cast
  exact le_trans (by ring_nf; exact le_rfl) h'

theorem pair_refine (hk : 0 < k)
    (hd : ∑ i : Cell 8, ∑ j : Cell 8, Real.sqrt (‖grid 8 i-grid 8 j‖^2 + 1/192) ≤
      4096*(53/100:ℝ)) :
    energy (grid (8*k)) (prob (Cell (8*k))) ≤ 53/100 := by
  unfold energy
  simp_rw [prob_cell]
  rw [show ∀ g : Cell (8*k) → Cell (8*k) → ℝ, ∀ c : ℝ,
         (∑ i, ∑ j, c*g i j) = c * ∑ i, ∑ j, g i j by
         intro g c; simp only [mul_sum]]
  rw [← mul_inv, inv_mul_le_iff₀ (by positivity), sum_refine_pair]
  have h := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ k^4 by positivity)
  simp only [mul_sum] at h
  have h' := (sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun j _ => pair_block hk i j))).trans h
  push_cast
  exact h'.trans (by ring_nf; exact le_rfl)

end Separation.Square.JumpWeights.GridMoment

namespace Separation.Square.JumpWeights

/-- Uniform mean distance bounds on every refinement of the eight by eight
grid. Both constants are rational and independent of the refinement. -/
theorem grid_constants {k : ℕ} (hk : 0 < k) :
    JumpEnergy.energy (grid (8*k)) (prob (Cell (8*k))) ≤ 53/100 ∧
      38/100 ≤ centerMean (8*k) :=
  ⟨GridMoment.pair_refine hk GridTable.pair_coarse,
   GridMoment.center_refine hk GridTable.center_coarse⟩

end Separation.Square.JumpWeights
