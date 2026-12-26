import Separation.JumpWindow

/-! # Unnormalized distance potential in the unit square -/
noncomputable section
namespace Separation.Square.Jump

def U {n : ℕ} (x : Fin n → Plane) (z : Plane) : ℝ :=
  ∑ i, ‖z - x i‖

end Separation.Square.Jump
