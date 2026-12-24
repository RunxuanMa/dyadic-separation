import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Separation.Contact

variable {E F I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : I → E →L[ℝ] ℝ) (D : I → E →L[ℝ] F) (B : J → E →L[ℝ] ℝ)

def Cone (S : Finset I) (W : Finset J) (v : E) : Prop :=
  (∀ i ∈ S, 0 ≤ A i v) ∧ ∀ j ∈ W, 0 ≤ B j v

/-- Exact parallel deletion trace ending with all derivatives openable.
No velocity witnessing simultaneous release is assumed. -/
inductive Chain : Finset I → Finset J → ℕ → Prop
  | last {S W} (h : ∀ i ∈ S, ¬∀ v, Cone A B S W v → A i v = 0) :
      Chain S W 0
  | next {S W T U k}
      (forced : ∃ i ∈ S, ∀ v, Cone A B S W v → A i v = 0)
      (pairs : ∀ i, i ∈ T ↔ i ∈ S ∧ ∀ v, Cone A B S W v → D i v = 0)
      (walls : ∀ j, j ∈ U ↔ j ∈ W ∧ ∀ v, Cone A B S W v → B j v = 0)
      (tail : Chain T U k) : Chain S W (k+1)

def Feasible (S : Finset I) (W : Finset J) (z : E) (h : ℝ) : Prop :=
  (∀ i ∈ S, h ≤ A i z + ‖D i z‖ ^ 2) ∧ ∀ j ∈ W, 0 ≤ B j z

end Separation.Contact
