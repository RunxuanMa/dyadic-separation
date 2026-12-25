import Separation.SquareDepth

/-! # Affine square-root charts for the twelve-site problem -/
noncomputable section
namespace Separation.Square.Twelve
open Filter Topology Real

abbrev Sites := Fin 12 → Plane

/-- The scalar radicand opens simply. The coefficient vector of the
independent lift coordinate is nonzero at the transition. -/
def RootData (s : ℝ) (f : ℝ → ℝ) (c : ℝ) (Y : ℝ × ℝ → Sites) (V : ℝ → Sites) : Prop :=
  f s = 0 ∧ 0 < c ∧ HasDerivAt f c s ∧ DifferentiableAt ℝ Y (s,0) ∧
    (∀ t u : ℝ, Y (t,u) = Y (t,0) + u • V t) ∧ ContinuousAt V s ∧ V s ≠ 0

end Separation.Square.Twelve
