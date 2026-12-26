import Jammed.AngularBasic
import Mathlib.Tactic.IntervalCases

/-! # The twelve rim displacements and angular-rate labels

In the rotated u,v coordinates the dodecagon is centred at the origin.
The first vertex is the upper end of its rightmost side. Positive indices
proceed counterclockwise. The unit displacements are tabulated separately
to make the closure equations transparent.
-/

noncomputable section
namespace Jammed.Plane.Angular

def halfSide : ℝ := H/2
def corner : ℝ := (1+r)/2

def rimPoint : ℕ → Pt
  | 0 => (halfSide,1/2)
  | 1 => (corner,corner)
  | 2 => (1/2,halfSide)
  | 3 => (-1/2,halfSide)
  | 4 => (-corner,corner)
  | 5 => (-halfSide,1/2)
  | 6 => (-halfSide,-1/2)
  | 7 => (-corner,-corner)
  | 8 => (-1/2,-halfSide)
  | 9 => (1/2,-halfSide)
  | 10 => (corner,-corner)
  | 11 => (halfSide,-1/2)
  | _ => 0

def dir : ℕ → Pt
  | 0 => (-1/2,r/2)
  | 1 => (-r/2,1/2)
  | 2 => (-1,0)
  | 3 => (-r/2,-1/2)
  | 4 => (-1/2,-r/2)
  | 5 => (0,-1)
  | 6 => (1/2,-r/2)
  | 7 => (r/2,-1/2)
  | 8 => (1,0)
  | 9 => (r/2,1/2)
  | 10 => (1/2,r/2)
  | 11 => (0,1)
  | _ => 0

def next (k : ℕ) : ℕ := (k+1)%12

theorem next_lt (k : ℕ) : next k < 12 := Nat.mod_lt _ (by decide)

theorem next_parity (k : ℕ) : next k % 2 ≠ k % 2 := by unfold next; omega

theorem rim_displacement {k : ℕ} (hk : k < 12) :
    rimPoint (next k) - rimPoint k = dir k := by
  interval_cases k <;> apply Prod.ext <;>
    norm_num [next, rimPoint, dir, halfSide, corner, H] <;> ring

theorem dir_unit {k : ℕ} (hk : k < 12) : dot (dir k) (dir k) = 1 := by
  interval_cases k <;> norm_num [dir, dot] <;> linear_combination r_sq / 4

/-- Edge-by-edge velocity test at one dodecagon. -/
def Cycle (v : ℕ → Pt) (t : ℕ → ℝ) : Prop :=
  ∀ k, k < 12 → Edge (v k) (v (next k)) (dir k) (t k)

/-- Angular rate constant on each parity of rim edges. -/
def Alternates (t : ℕ → ℝ) : Prop :=
  ∀ k, k < 12 → t k = if k % 2 = 0 then t 0 else t 1

abbrev Field := ℤ → ℤ → ℝ
abbrev Rims := ℤ → ℤ → ℕ → Pt
abbrev Mask := ℤ → ℤ → Prop

/-- The two rates in the northeast grid patch, followed by the vertical
right side and horizontal top side of each dodecagon. -/
structure Rates where
  α : Field
  β : Field
  ξ : Field
  η : Field

def Rates.atRim (g : Rates) (i j : ℤ) : ℕ → ℝ
  | 0 => g.α i j
  | 1 => g.β i j
  | 2 => g.η i j
  | 3 => g.β (i-1) j
  | 4 => g.α (i-1) j
  | 5 => g.ξ (i-1) j
  | 6 => g.α (i-1) (j-1)
  | 7 => g.β (i-1) (j-1)
  | 8 => g.η i (j-1)
  | 9 => g.β i (j-1)
  | 10 => g.α i (j-1)
  | 11 => g.ξ i j
  | _ => 0

def Rates.Tracks (g : Rates) (v : Rims) : Prop :=
  ∀ i j, Cycle (v i j) (g.atRim i j)

def Rates.Flat (g : Rates) (A B : ℝ) : Prop :=
  ∀ i j, g.α i j = A ∧ g.β i j = B ∧ g.ξ i j = B ∧ g.η i j = A

theorem Rates.Flat.atRim {g : Rates} {A B : ℝ} (h : g.Flat A B) (i j : ℤ)
    {k : ℕ} (hk : k < 12) : g.atRim i j k = if k % 2 = 0 then A else B := by
  have ha := fun i j => (h i j).1
  have hb := fun i j => (h i j).2.1
  have hx := fun i j => (h i j).2.2.1
  have hy := fun i j => (h i j).2.2.2
  interval_cases k <;> norm_num [Rates.atRim, ha, hb, hx, hy]

end Jammed.Plane.Angular
