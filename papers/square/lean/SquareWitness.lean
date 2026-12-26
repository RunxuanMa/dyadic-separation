import Placement
import RoomWave
import Separation.JumpSize

/-! A strict interior certificate for actual square packings. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Geometry Jump

def embed (j : ℕ) (t : ℝ) (f : ℤ → ℝ) (a : Site j) : Plane :=
  WithLp.toLp 2 ![px j f (col a) (row a) / side j, py j t f (col a) (row a) / side j]

def pack (j : ℕ) (t : ℝ) (f : ℤ → ℝ) (i : Fin (population j)) : Plane :=
  embed j t f (number j i)

def spacing (j : ℕ) (u : ℝ) := Real.sqrt (threshold j u) / side j

variable {j : ℕ} {u t : ℝ} {f : ℤ → ℝ}

lemma pack_inside (hj : 3 ≤ j) (h : Pattern j t u f) (i : Fin (population j)) :
    Inside (pack j t f i) := by
  have ha := side_pos hj
  obtain ⟨⟨hx,hx'⟩,⟨hy,hy'⟩⟩ := h.inside hj (number j i)
  intro k'
  fin_cases k'
  · exact ⟨div_nonneg hx ha.le, (div_le_one ha).mpr hx'⟩
  · exact ⟨div_nonneg hy ha.le, (div_le_one ha).mpr hy'⟩

lemma distance_formula (j : ℕ) (t : ℝ) (f : ℤ → ℝ) (a b : Site j) :
    ‖embed j t f a - embed j t f b‖^2 =
      distSq j t f (col b) (row b) (col a) (row a) / side j ^ 2 := by
  rw [Square.norm_eq]
  change (px j f (col a) (row a)/side j - px j f (col b) (row b)/side j)^2 +
    (py j t f (col a) (row a)/side j - py j t f (col b) (row b)/side j)^2 = _
  rw [← sub_div,← sub_div,div_pow,div_pow,← add_div]
  rfl

theorem pack_fits (hj : 3 ≤ j) (h : Pattern j t u f) :
    pack j t f ∈ levelAt N B (spacing j u) := by
  refine ⟨?_, fun i => inside_iff.mp (pack_inside hj h i)⟩
  intro i l hil
  unfold pack spacing
  rw [add_zero,distance_formula,div_pow,
    Real.sq_sqrt (threshold_range hj h.target.1 h.target.2).1.le]
  exact div_le_div_of_nonneg_right (h.pairs hj ((number j).injective.ne hil.symm))
    (sq_nonneg _)

lemma spacing_strict (hj : 3 ≤ j) {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 12)
    (hv : u < v) : spacing j u < spacing j v := by
  have ht := (threshold_range hj hu hu').1
  have hh : threshold j u < threshold j v := by
    unfold threshold
    nlinarith [mul_pos (sub_pos.mpr hv) (rate_range hj).1]
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt ht.le hh) (side_pos hj)

/-- An actual packing at the strictly larger spacing. -/
theorem room_witness (hj : 3 ≤ j) :
    pack j bigTilt (bigWave j) ∈ levelAt N B (spacing j 11) :=
  pack_fits hj (big_pattern hj)

/-- Every phase target in this interval is strictly inside the feasible
range, for the original number of points and the original unit square. -/
theorem interior (hj : 3 ≤ j) (hu : 0 ≤ u) (hu' : u < 11) :
    0 < spacing j u ∧ Room (population j) (spacing j u) := by
  have h : u ≤ 12 := by linarith
  exact ⟨div_pos (Real.sqrt_pos.mpr (threshold_range hj hu h).1) (side_pos hj),
    spacing j 11, spacing_strict hj hu h hu', _, room_witness hj⟩

end Separation.Square.InfiniteJumps.Grid
