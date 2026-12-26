import Jammed.AngularNet

/-! # One-dimensional coordinates of a stretched square array

The frame in u,v coordinates is the union of three Cartesian products.
The line sets below describe band positions, offsets of ±1/2 at the
centres, and the grids in the square patches.
-/

noncomputable section
namespace Jammed.Plane.Expanded
open Angular

structure Sheet where
  c : ℤ → ℝ
  s : ℤ → ℕ

namespace Sheet

structure Valid (d : Sheet) (m p : ℕ) : Prop where
  size : 3 ≤ m
  orig : d.c 0 = 0
  edge : ∀ i, d.c (i+1) = d.c i + H + d.s i
  odd : ∀ i, d.c (-i) = -d.c i
  top : d.c m = m*H + p
  shift : ∀ i : ℤ, d.c (i+2*m) = d.c i + 2*d.c m
  total : ∑ i ∈ Finset.range m, d.s i = p

def B (d : Sheet) (u : ℝ) : Prop :=
  ∃ i : ℤ, ∃ k : ℕ, k ≤ d.s i ∧ u = d.c i + halfSide + k
def D (d : Sheet) (u : ℝ) : Prop :=
  ∃ i : ℤ, ∃ b : ℕ, b ≤ 1 ∧ u = d.c i - 1/2 + b
def P (d : Sheet) (u : ℝ) : Prop :=
  ∃ i : ℤ, ∃ k : ℕ, k ≤ d.s i + 1 ∧ u = d.c i + corner + k

def Frame (d : Sheet) (x : Pt) : Prop :=
  (d.B x.1 ∧ d.D x.2) ∨ (d.D x.1 ∧ d.B x.2) ∨ (d.P x.1 ∧ d.P x.2)

def C (d : Sheet) (i j : ℤ) : Pt := (d.c i, d.c j)

def net (d : Sheet) (f : Mask) (phase : ℤ → ℤ → ℕ) : Net where
  c := d.c
  s := d.s
  full := f
  phase := phase

def Box (T : ℝ) (x : Pt) : Prop :=
  0 ≤ x.1+x.2 ∧ x.1+x.2 ≤ 2*T ∧ 0 ≤ x.1-x.2 ∧ x.1-x.2 ≤ 2*T

end Sheet
end Jammed.Plane.Expanded
