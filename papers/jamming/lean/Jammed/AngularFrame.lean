import Jammed.AngularGrid
import Jammed.AngularPeriod

/-! # Velocities, incidences and bars of the extended frame

A patch is indexed by its southwest dodecagon. A horizontal band is
indexed by the dodecagon at its left end and a vertical band by the
one below. Grid dimensions count edges. A zero band width is allowed.
-/

noncomputable section
namespace Jammed.Plane.Angular

def under : Pt := (1/2,-r/2)
def above : Pt := (1/2,r/2)
def west : Pt := (-r/2,1/2)
def east : Pt := (r/2,1/2)

theorem unit_ex : dot ex ex = 1 := by norm_num [dot, ex]
theorem unit_ey : dot ey ey = 1 := by norm_num [dot, ey]

theorem cross_axes : cross ex ey ≠ 0 := by norm_num [cross, ex, ey]

theorem cross_under : cross ex under ≠ 0 := by
  norm_num [cross, under, ex, r_pos.ne']

theorem cross_above : cross ex above ≠ 0 := by
  norm_num [cross, above, ex, r_pos.ne']

theorem cross_west : cross ey west ≠ 0 := by
  norm_num [cross, west, ey, r_pos.ne']

theorem cross_east : cross ey east ≠ 0 := by
  norm_num [cross, east, ey, r_pos.ne']

structure Frame where
  rim : Rims
  patch : ℤ → ℤ → Array2
  bandX : ℤ → ℤ → Array2
  bandY : ℤ → ℤ → Array2

namespace Frame

/-- The corners of the three grids occur on dodecagon rims. -/
structure Joined (f : Frame) (s : Gaps) : Prop where
  p00 : ∀ i j, f.patch i j 0 0 = f.rim i j 1
  p10 : ∀ i j, f.patch i j (s i+1) 0 = f.rim (i+1) j 4
  p01 : ∀ i j, f.patch i j 0 (s j+1) = f.rim i (j+1) 10
  p11 : ∀ i j, f.patch i j (s i+1) (s j+1) = f.rim (i+1) (j+1) 7
  x00 : ∀ i j, f.bandX i j 0 0 = f.rim i j 11
  x10 : ∀ i j, f.bandX i j (s i) 0 = f.rim (i+1) j 6
  x01 : ∀ i j, f.bandX i j 0 1 = f.rim i j 0
  x11 : ∀ i j, f.bandX i j (s i) 1 = f.rim (i+1) j 5
  y00 : ∀ i j, f.bandY i j 0 0 = f.rim i j 3
  y10 : ∀ i j, f.bandY i j 1 0 = f.rim i j 2
  y01 : ∀ i j, f.bandY i j 0 (s j) = f.rim i (j+1) 8
  y11 : ∀ i j, f.bandY i j 1 (s j) = f.rim i (j+1) 9

/-- Local bar constraints, with no angular hypotheses. -/
structure Bars (f : Frame) (s : Gaps) : Prop where
  grid : ∀ i j, Grid (s i+1) (s j+1) (f.patch i j) ex ey
  gridX : ∀ i j, Grid (s i) 1 (f.bandX i j) ex ey
  gridY : ∀ i j, Grid 1 (s j) (f.bandY i j) ex ey
  bottom : ∀ i j, Strip (s i) (fun a => f.patch i j a 0)
    (fun a => f.bandX i j a 1) ex under
  top : ∀ i j, Strip (s i) (fun a => f.patch i j a (s j+1))
    (fun a => f.bandX i (j+1) a 0) ex above
  left : ∀ i j, Strip (s j) (f.patch i j 0) (f.bandY i j 1) ey west
  right : ∀ i j, Strip (s j) (f.patch i j (s i+1)) (f.bandY (i+1) j 0) ey east

def rates (f : Frame) : Rates where
  α i j := cross ex (f.patch i j 1 0 - f.patch i j 0 0)
  β i j := cross ey (f.patch i j 0 1 - f.patch i j 0 0)
  ξ i j := cross ey (f.bandX i j 0 1 - f.bandX i j 0 0)
  η i j := cross ex (f.bandY i j 1 0 - f.bandY i j 0 0)

namespace Bars
variable {f : Frame} {s : Gaps}

theorem rows (h : f.Bars s) (i j : ℤ) {k : ℕ} (hk : k ≤ s j+1) :
    Run (s i+1) (fun a => f.patch i j a k) ex (f.rates.α i j) :=
  (h.grid i j).rows cross_axes ((h.bottom i j).base_run cross_under
    (((h.bottom i j).base 0 (Nat.zero_le _)).rate unit_ex)) hk

theorem cols (h : f.Bars s) (i j : ℤ) {k : ℕ} (hk : k ≤ s i+1) :
    Run (s j+1) (f.patch i j k) ey (f.rates.β i j) :=
  (h.grid i j).swap.rows (cross_flip cross_axes) ((h.left i j).base_run cross_west
    (((h.left i j).base 0 (Nat.zero_le _)).rate unit_ey)) hk

theorem xcross (h : f.Bars s) (i j : ℤ) {k : ℕ} (hk : k ≤ s i) :
    Edge (f.bandX i j k 0) (f.bandX i j k 1) ey (f.rates.ξ i j) :=
  (h.gridX i j).swap.across (cross_flip cross_axes) (show 0 < 1 by decide)
    (((h.gridX i j).col 0 0 (Nat.zero_le _) (by decide)).rate unit_ey) hk

theorem ycross (h : f.Bars s) (i j : ℤ) {k : ℕ} (hk : k ≤ s j) :
    Edge (f.bandY i j 0 k) (f.bandY i j 1 k) ex (f.rates.η i j) :=
  (h.gridY i j).across cross_axes (show 0 < 1 by decide)
    (((h.gridY i j).row 0 0 (by decide) (Nat.zero_le _)).rate unit_ex) hk

theorem spans (h : f.Bars s) (hj : f.Joined s) : f.rates.Spans f.rim s where
  horiz i j := by
    have he := (h.rows i j (Nat.zero_le _)).total le_rfl
    simpa only [Nat.cast_add, Nat.cast_one, hj.p00, hj.p10] using he
  vert i j := by
    have he := (h.cols i j (Nat.zero_le _)).total le_rfl
    simpa only [Nat.cast_add, Nat.cast_one, hj.p00, hj.p01] using he

end Bars
end Frame
end Jammed.Plane.Angular
