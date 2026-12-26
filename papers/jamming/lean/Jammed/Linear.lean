import Jammed.Expanded
import Jammed.Refinement

/-! # Linearly many physical radii with uniform exponential multiplicity

The two-parameter construction is discharged here. The closed-band version
in Jammed.Spectrum includes the endpoints and has a square-root mesh.
-/

noncomputable section
namespace Jammed.Plane.Expanded
open Finset Filter Jammed.Population Refinement Polynomial

theorem inventory {m p : ℕ} (hm : 3 ≤ m) (hp : p ≤ m) (k : ℕ) :
    ∃ D : Finset (Finset Pt), (∀ Y ∈ D, Jam (Board.base m + E m p + k) (R' m p) Y) ∧
      (∀ Y ∈ D, ∀ Z ∈ D, Equivalent 1 Y Z → Y = Z) ∧
      2^(Board.F m) * (((1 + 40*X^4 + 93*X^5 + 38*X^6 + 2*X^7 : ℕ[X])^(Board.H m)).coeff k) ≤
        8 * D.card :=
  (realized m p hm hp).inventory (by omega) k

theorem band {a b : ℝ} (ha : lower < a) (hab : a < b) (hb : b < upper) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ∃ D : Finset ℝ, c * n ≤ (D.card:ℝ) ∧
        (∀ ρ ∈ D, Interior n ρ ∧ fraction n ρ ∈ Set.Icc a b ∧ Rich n ρ c) ∧
        (∀ φ ∈ Set.Icc a b, ∃ ρ ∈ D, |fraction n ρ - φ| ≤ C/n) :=
  Refinement.band realized_geometry ha hab hb

theorem many_radii :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ D : Finset ℝ, c * n ≤ (D.card:ℝ) ∧
        ∀ ρ ∈ D, Interior n ρ ∧ Rich n ρ c :=
  Refinement.many_radii realized_geometry

end Jammed.Plane.Expanded
