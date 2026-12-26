import Jammed.AngularFreeze

/-! # One-sided unit constraints and the periodicity interface -/

noncomputable section
namespace Jammed.Plane.Angular

def Strut (p q u : Pt) : Prop := 0 ≤ dot u (q-p)

namespace Net

/-- No stationary contacts are assumed. Every unit contact has
nonnegative first variation of length. -/
def UnitStruts (d : Net) (V : Pt → Pt) : Prop :=
  ∀ ⦃x y⦄, d.Site x → d.Site y → dot (y-x) (y-x) = 1 → 0 ≤ dot (y-x) (V y - V x)

/-- A common positive index period in the two directions. The real
translation is shared. Neither the mask nor the phases need a period. -/
structure Periodic (d : Net) (n : ℕ) (V : Pt → Pt) : Prop where
  stretch : ∀ i : ℤ, d.s (i+n) = d.s i
  shift : ∃ U : ℝ, (∀ i : ℤ, d.c (i+n) = d.c i + U) ∧
    (∀ x : Pt, V (x + (U,0)) = V x) ∧ (∀ x : Pt, V (x + (0,U)) = V x)

end Net
end Jammed.Plane.Angular
