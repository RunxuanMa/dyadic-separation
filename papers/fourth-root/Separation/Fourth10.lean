import Separation.Fourth10Fixed
import Separation.Fourth16Depth

/-! # Ten sites: fourth-order opening in the unit square -/
noncomputable section
namespace Separation.Fourth.Example10
open Deletion Geometry

theorem square : RealFeas inward offset (level data) (position data) 0 :=
  checked.feasible

theorem depth_eq : depth (M data) (start data) = 2 := checked.depth_two

theorem exact_opening :
    RealExactOrder (position data) inward offset (level data) 2 :=
  checked.fourth_order

/-- A two-sided flex rules out sharpness for any differentiable score. -/
theorem line :
    ∃ w : Velocity 10, w ≠ 0 ∧ Admissible (M data) (start data) w ∧
      Admissible (M data) (start data) (-w) := by
  refine ⟨move data.u,?_,checked.first_motion,?_⟩
  · intro e
    have he := checked.support
    simp only [sourceCheck,Bool.and_eq_true] at he
    apply pairApart_sound he.1.2
    change move data.u data.leave.1 = move data.u data.leave.2
    rw [e]
    rfl
  have complete : ∀ i j : Fin 10, i ≠ j →
      raw data.P data.L (.edge i j) →
      dp (diff (data.P i) (data.P j)) (diff (data.u i) (data.u j)) = (0,0) := by
    decide +kernel
  have face : ∀ i : Fin 10, ∀ j : Fin 2, ∀ u : Bool,
      raw data.P data.L (.side i (j,u)) → wallDir (data.u i) (j,u) = (0,0) := by
    decide +kernel
  constructor
  · intro i j he
    have hz := calc_move data data.u i j
    rw [complete i j he.1 ((checked.edge_iff i j).mp he),val_zero,calc_edge_row checked] at hz
    have heq := (mul_eq_zero.mp hz).resolve_left checked.side_pos.ne'
    simp only [row,M,model,Pi.neg_apply,inner_neg_right] at heq ⊢
    linarith
  intro i f hf
  rcases f with ⟨j,s⟩
  have hz := val_wallDir (j,s) (data.u i)
  rw [face i j s ((checked.wall_iff _ _).mp hf),val_zero] at hz
  simp [M,model,move,← hz]

end Separation.Fourth.Example10
end
