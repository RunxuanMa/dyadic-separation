import Separation.SquareGrowth

/-! # Ordered pair energy of a finite signed distribution in the plane -/

noncomputable section
namespace Separation.Square.JumpEnergy

/-- Ordered pairs, without the factor `1/2`. Weights may be signed. -/
def energy {ι : Type*} [Fintype ι] (X : ι → Plane) (w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, w i * w j * ‖X i - X j‖

end Separation.Square.JumpEnergy
