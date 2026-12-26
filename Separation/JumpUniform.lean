import Separation.JumpWeightsBase

/-! # Cell centers in the unit square and uniform site capacities -/
noncomputable section
namespace Separation.Square.JumpWeights
open Finset

abbrev Cell (m : ℕ) := Fin 2 → Fin m

def grid (m : ℕ) (i : Cell m) : Plane :=
  WithLp.toLp 2 (fun a => ((i a).val + (1:ℝ)/2)/m)

def center : Plane := WithLp.toLp 2 (fun _ => (1:ℝ)/2)

def prob (ι : Type) [Fintype ι] : ι → ℝ := fun _ => (Fintype.card ι : ℝ)⁻¹

def centerMean (m : ℕ) : ℝ :=
  ∑ j, prob (Cell m) j * ‖center - grid m j‖

lemma card_cell (m : ℕ) : Fintype.card (Cell m) = m^2 := by
  simp [Cell]

lemma prob_nonneg (ι : Type) [Fintype ι] : 0 ≤ prob ι := by
  intro i
  change (0:ℝ) ≤ (Fintype.card ι : ℝ)⁻¹
  positivity

lemma prob_cell {m : ℕ} (i : Cell m) : prob (Cell m) i = ((m:ℝ)^2)⁻¹ := by
  rw [prob,card_cell,Nat.cast_pow]

lemma sum_prob {m : ℕ} (hm : 0 < m) : ∑ i, prob (Cell m) i = 1 := by
  simp only [prob,sum_const,card_univ,nsmul_eq_mul,card_cell,Nat.cast_pow]
  exact mul_inv_cancel₀ (by positivity)

lemma center_inside : Inside center := by
  intro a
  change (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 ≤ 1
  norm_num

lemma grid_inside {m : ℕ} (i : Cell m) : Inside (grid m i) := by
  intro a
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt (i a).isLt)
  have h : ((i a).val:ℝ) + 1 ≤ m := by exact_mod_cast (i a).isLt
  change (0:ℝ) ≤ ((i a).val + (1:ℝ)/2)/m ∧ ((i a).val + (1:ℝ)/2)/m ≤ 1
  exact ⟨by positivity,(div_le_iff₀ hm).mpr (by linarith)⟩

end Separation.Square.JumpWeights
