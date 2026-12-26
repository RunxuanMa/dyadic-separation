import Separation.JumpWeightsShape
import Separation.JumpEnergy

/-! # Finite capacity models satisfy the dense-end curvature hypotheses -/
noncomputable section
namespace Separation.Square.JumpWeights
open JumpEnergy Set
variable {ι : Type*} [Fintype ι] {X : ι → Plane} {p : ι → ℝ}
    {a₀ R D U : ℝ} {o : Plane} {A : Finset ι}

/-- The curvature inputs require estimates only for the *full* distribution.
There are no hypotheses on any optimizer of the varying-mass problem. -/
theorem dense_inputs (hp : 0 ≤ p) (hs : ∑ i, p i = 1) (hX : ∀ i, Inside (X i))
    (h₀ : 0 ≤ a₀) (hR : 0 ≤ R) (hA : 1-a₀ < ∑ i ∈ A, p i)
    (hgap : ∀ i, R < ‖X i-o‖ → ∀ j ∈ A, potential X p j + 2*(1-a₀) ≤ potential X p i)
    (hD : energy X p ≤ D) (hU : ∀ i, U ≤ potential X p i) :
    ConcaveOn ℝ (Ioc a₀ 1) (fun a => optimum X p a - 2*R*a^2) ∧
      optimum X p 1 ≤ D ∧
      ∀ a ∈ Ioo a₀ 1, optimum X p a ≤ optimum X p 1 - 2*U*(1-a) + 2*R*(1-a)^2 := by
  have hloc (v : ι → ℝ) (hv : ∀ i, v i ≠ 0 → ‖X i-o‖ ≤ R) :
      energy X v ≤ 2*R*(∑ i, v i)^2 := local_bound hR hv
  exact ⟨adjusted_concave hp hs hX h₀ hA hgap hloc,(full X hp hs).trans_le hD,
    endpoint hp hs hX h₀ hA hgap hU hloc⟩

end Separation.Square.JumpWeights
