import Jammed.Strict

/-! # Interface for a square array extended by p strips

The geometric realization is an explicit hypothesis of the arithmetic
refinement theorem. Each strip increases the center-box side by √2 in
diameter-one units. F and H still count the two kinds of choices on
the original checkerboard.
-/

noncomputable section
namespace Jammed.Plane.Refinement
open Jammed.Population

def E (m p : ℕ) : ℕ := 16*m*p + 2*p^2 + 2*p

def R' (m p : ℕ) : ℝ := 1/(2*(Real.sqrt 2*((m:ℝ)*H+p)+1))

def ManyExpanded (m p n k : ℕ) : Prop :=
  ∃ f : (Fin k → Bool) → Finset Pt, Function.Injective f ∧ ∀ t, Jam n (R' m p) (f t)

def Geometry : Prop :=
  ∀ m p a b : ℕ, 3 ≤ m → p ≤ m → a+b ≤ Board.H m →
    ManyExpanded m p (Board.base m + E m p + 4*a + 7*b) (Board.F m + b)

theorem radius_pos (m p : ℕ) : 0 < R' m p := by
  have h := H_pos
  unfold R'
  positivity

theorem radius_le (m p : ℕ) : R' m p ≤ R m := by
  have h := H_pos
  unfold R' R Population.radius L
  apply one_div_le_one_div_of_le (by positivity)
  linarith only [mul_nonneg sqrt2_pos.le (Nat.cast_nonneg p)]

theorem room {m p n : ℕ} (hm : 3 ≤ m)
    (hn : n ≤ 23*(m-1)^2 + 4*(m-1) + 7*(m-1-1)^2) : Interior n (R' m p) := by
  obtain ⟨_,σ,hs,hx⟩ := Plane.room hm hn
  exact ⟨radius_pos m p,σ,(radius_le m p).trans_lt hs,hx⟩

end Jammed.Plane.Refinement
