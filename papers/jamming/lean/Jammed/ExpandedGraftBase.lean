import Jammed.RefinementBase
import Jammed.AngularRim

/-! # Interface for the extended frame before filling the optional sites

Unit diameter coordinates u, v give a diamond with sides u ± v = 0, 2T.
The complete rims imply enough clearance from the four sides for all
fillings, so there is no extra boundary condition at the optional sites.
-/

noncomputable section
namespace Jammed.Plane.Refinement
open Jammed.Population

def T (m p : ℕ) : ℝ := (m:ℝ)*H + p

def BoxUV (t : ℝ) (x : Pt) : Prop :=
  (0 ≤ x.1+x.2 ∧ x.1+x.2 ≤ 2*t) ∧ (0 ≤ x.1-x.2 ∧ x.1-x.2 ≤ 2*t)

structure PlayUV (t : ℝ) (S : Finset Pt) (V : Pt → Pt) : Prop where
  strut : ∀ x ∈ S, ∀ y ∈ S, dist2 x y = 1 → 0 ≤ dot (y-x) (V y-V x)
  loX : ∀ x ∈ S, x.1+x.2 = 0 → 0 ≤ (V x).1+(V x).2
  hiX : ∀ x ∈ S, x.1+x.2 = 2*t → (V x).1+(V x).2 ≤ 0
  loY : ∀ x ∈ S, x.1-x.2 = 0 → 0 ≤ (V x).1-(V x).2
  hiY : ∀ x ∈ S, x.1-x.2 = 2*t → (V x).1-(V x).2 ≤ 0

structure SoundUV (t : ℝ) (S : Finset Pt) : Prop where
  box : ∀ x ∈ S, BoxUV t x
  sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ dist2 x y
  pin : ∀ V, PlayUV t S V → ∀ x ∈ S, V x = 0

structure SitesUV {h : ℕ} (S : Finset Pt) (c : Fin h → Pt) : Prop where
  rim : ∀ i, ∀ j : ℕ, j < 12 → c i + Angular.rimPoint j ∈ S
  clear : ∀ i, ∀ x ∈ S, H ≤ dist2 (c i) x
  apart : ∀ i j, i ≠ j → H^2 ≤ dist2 (c i) (c j)

def Required (m p : ℕ) : Prop :=
  ∃ K : (Fin (Board.F m) → Bool) → Finset Pt, ∃ c : Fin (Board.H m) → Pt,
    Function.Injective K ∧ ∀ t, (K t).card = Board.base m + E m p ∧
      SoundUV (T m p) (K t) ∧ SitesUV (K t) c

end Jammed.Plane.Refinement
