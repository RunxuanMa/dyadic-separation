import Separation.SquareGrowth

/-! # Alternately shifted rows, in the unit square -/
noncomputable section
namespace Separation.Square.Stagger
abbrev Site (m k : ℕ) := Fin (m+1) × Fin (k+1)
structure Shape (m k : ℕ) (d h : ℝ) : Prop where
  mpos : 1 ≤ m
  kpos : 1 ≤ k
  dpos : 0 < d
  dlt : d < 1/2
  hpos : 0 < h
  unit : d^2+h^2 = 1
  fit : (m:ℝ)+d = (k:ℝ)*h

def off (j : ℕ) (d : ℝ) : ℝ := if j % 2 = 0 then 0 else d
def grid {m k : ℕ} (d h : ℝ) (p : Site m k) : Plane :=
  WithLp.toLp 2 ![((p.1.val:ℝ)+off p.2.val d)/((m:ℝ)+d),
    (p.2.val:ℝ)*h/((m:ℝ)+d)]

end Separation.Square.Stagger
