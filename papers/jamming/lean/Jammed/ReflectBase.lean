import Jammed.ExpandedGraftBase

/-! # Extending a diamond velocity by four wall reflections

The wall coordinates are u+v and u-v. The reflection group preserves
the two families of parallel walls. Gaps and moving contacts on each
of the four walls are imposed only on the finite cut.
-/

noncomputable section
namespace Jammed.Plane.Reflect
open Refinement

structure Symmetric (t : ℝ) (S : Pt → Prop) : Prop where
  swap : ∀ x : Pt, S (x.2,x.1) ↔ S x
  neg : ∀ x : Pt, S (-x.1,-x.2) ↔ S x
  plus : ∀ x : Pt, S (x.1+2*t,x.2+2*t) ↔ S x
  minus : ∀ x : Pt, S (x.1+2*t,x.2-2*t) ↔ S x

def Cut (t : ℝ) (S : Pt → Prop) (K : Finset Pt) : Prop :=
  ∀ x, x ∈ K ↔ S x ∧ BoxUV t x

structure Boundary (t : ℝ) (K : Finset Pt) : Prop where
  gapX : ∀ x ∈ K, (x.1+x.2 = 0 ∨ 1 ≤ x.1+x.2) ∧
    (x.1+x.2 = 2*t ∨ 1 ≤ 2*t-(x.1+x.2))
  gapY : ∀ x ∈ K, (x.1-x.2 = 0 ∨ 1 ≤ x.1-x.2) ∧
    (x.1-x.2 = 2*t ∨ 1 ≤ 2*t-(x.1-x.2))
  edgeX : ∀ x ∈ K, x.1+x.2 = 0 ∨ x.1+x.2 = 2*t →
    ∃ y ∈ K, dist2 x y = 1 ∧ y.1+y.2 ≠ x.1+x.2
  edgeY : ∀ x ∈ K, x.1-x.2 = 0 ∨ x.1-x.2 = 2*t →
    ∃ y ∈ K, dist2 x y = 1 ∧ y.1-y.2 ≠ x.1-x.2

structure Extension (t : ℝ) (S : Pt → Prop) (K : Finset Pt) (V W : Pt → Pt) : Prop where
  periodX : ∀ x : Pt, W (x + (4*t,0)) = W x
  periodY : ∀ x : Pt, W (x + (0,4*t)) = W x
  strut : ∀ ⦃x y⦄, S x → S y → dot (y-x) (y-x) = 1 → 0 ≤ dot (y-x) (W y-W x)
  positive : ∀ x : Pt, x.1 = x.2 → (W x).1 = (W x).2
  negative : ∀ x : Pt, x.1 = -x.2 → (W x).1 = -(W x).2
  fixed : (∀ ⦃x⦄, S x → W x = 0) → ∀ x ∈ K, V x = 0

end Jammed.Plane.Reflect
