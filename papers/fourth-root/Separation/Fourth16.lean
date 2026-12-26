import Separation.Fourth16Gradient

/-! # Sixteen sites: a sharp local fourth root of the unit-square score

The score runs through every unordered pair exactly once. The quantifier
over competitors is restricted to each sufficiently small fixed closed ball.
No assumption of global optimality is made.
-/
noncomputable section
namespace Separation.Fourth.Example16
open Geometry Distance Deletion Filter Topology

theorem square : RealFeas inward offset (level data) X 0 := checked.feasible

theorem depth_eq : depth (M data) (start data) = 2 := checked.depth_two

theorem exact_opening :
    RealExactOrder X inward offset (level data) 2 := checked.fourth_order

def spacing : ℝ := Real.sqrt (level data)

lemma squared : spacing^2 = level data :=
  Real.sq_sqrt (div_pos (by norm_num : (0:ℝ) < 8) (sq_pos_of_pos checked.side_pos)).le

lemma spacing_pos : 0 < spacing :=
  Real.sqrt_pos.mpr (div_pos (by norm_num : (0:ℝ) < 8) (sq_pos_of_pos checked.side_pos))

lemma spacing_formula : spacing = Real.sqrt 8 / (6 + 2 * Real.sqrt 3) := by
  rw [spacing,level,Real.sqrt_div (by norm_num),Real.sqrt_sq checked.side_pos.le]
  have he : val data.L = 6 + 2 * Real.sqrt 3 := by
    change val (6,2) = _
    norm_num [val]
  rw [he]

theorem local_fourth_root :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∃ c, 0 < c ∧
      Tendsto (fun h => Geometry.Fourth.nearLoss T inward offset (level data) X R
        (2*spacing*h+h^2) / h ^ (1/4 : ℝ)) (𝓝[>] 0) (𝓝 c) := by
  have ht : X ∈ Trace inward offset (spacing ^ 2) := by
    rw [squared]
    exact (mem_trace_iff X inward offset (level data)).mpr ⟨square,checked.core_empty⟩
  have hneg : Geometry.Fourth.Descent T inward offset (spacing ^ 2) X := by
    rw [squared]
    exact descent
  have ha : (pairs (active X inward offset (spacing ^ 2))).Nonempty := by
    rw [squared]
    exact ⟨(data.stay.1,data.stay.2),(mem_pairs _ _).mpr checked.forced1.1.1⟩
  have hd : rounds inward offset (spacing ^ 2) X = 2 := by
    rw [squared]
    exact depth_eq
  filter_upwards [Geometry.Fourth.sharpFourth listed spacing_pos ht hneg ha hd] with R hR
  obtain ⟨a,hp,_,hl⟩ := hR
  rw [squared] at hl
  exact ⟨_,mul_pos hp (Real.rpow_pos_of_pos (mul_pos (by norm_num) spacing_pos) _),hl⟩

end Separation.Fourth.Example16
end
