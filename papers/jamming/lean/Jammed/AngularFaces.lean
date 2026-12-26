import Jammed.AngularRimStress
import Jammed.AngularGridStress
import Jammed.AngularStripStress

/-! # The eight regions assigned to an index pair

The dodecagon is treated as empty at this stage. Every region uses
the counterclockwise orientation for its boundary flux.
-/

noncomputable section
namespace Jammed.Plane.Angular.Frame

def area (f : Frame) (s : Gaps) (i j : ℤ) :=
  ((perimeter (f.rim i j) + rectangle (s i+1) (s j+1) (f.patch i j)) +
    (rectangle (s i) 1 (f.bandX i j) + rectangle 1 (s j) (f.bandY i j))) +
  ((-stripFlux (s i) (fun a => f.patch i j a 0) (fun a => f.bandX i j a 1) ex under +
    stripFlux (s i) (fun a => f.patch i j a (s j+1)) (fun a => f.bandX i (j+1) a 0) ex above) +
   (stripFlux (s j) (f.patch i j 0) (f.bandY i j 1) ey west +
    -stripFlux (s j) (f.patch i j (s i+1)) (f.bandY (i+1) j 0) ey east))

structure Sharp (f : Frame) (s : Gaps) (i j : ℤ) : Prop where
  rim : RimBars (f.rim i j)
  grid : Grid (s i+1) (s j+1) (f.patch i j) ex ey
  gridX : 0 < s i → Grid (s i) 1 (f.bandX i j) ex ey
  gridY : 0 < s j → Grid 1 (s j) (f.bandY i j) ex ey
  bottom : Strip (s i) (fun a => f.patch i j a 0) (fun a => f.bandX i j a 1) ex under
  top : Strip (s i) (fun a => f.patch i j a (s j+1)) (fun a => f.bandX i (j+1) a 0) ex above
  left : Strip (s j) (f.patch i j 0) (f.bandY i j 1) ey west
  right : Strip (s j) (f.patch i j (s i+1)) (f.bandY (i+1) j 0) ey east

variable {f : Frame} {s : Gaps} {i j : ℤ}

theorem Struts.tight (h : f.Struts s) (hr : RimStruts (f.rim i j)) :
    Tight (f.area s i j) (f.Sharp s i j) := by
  have a := hr.tight.add (h.grid i j).tight
  have b := (h.gridX i j).tight.add (h.gridY i j).tight
  have c := ((h.bottom i j).neg turn_under).add ((h.top i j).pos turn_above)
  have e := ((h.left i j).pos turn_west).add ((h.right i j).neg turn_east)
  apply ((a.add b).add (c.add e)).map
  rintro ⟨⟨⟨g₀,g₁⟩,⟨g₂,g₃⟩⟩,⟨⟨g₄,g₅⟩,⟨g₆,g₇⟩⟩⟩
  exact ⟨g₀, g₁ (Nat.succ_pos _) (Nat.succ_pos _), fun hi => g₂ hi (by decide),
    g₃ (by decide), g₄, g₅, g₆, g₇⟩

theorem Sharp.bandX (h : f.Sharp s i j) (hj : f.Joined s) :
    Grid (s i) 1 (f.bandX i j) ex ey := by
  by_cases hi : 0 < s i
  · exact h.gridX hi
  constructor
  · intro a b ha
    omega
  · intro a b ha hb
    rw [show a = 0 by omega, show b = 0 by omega, hj.x00, hj.x01]
    exact h.rim 11 (by decide)

theorem Sharp.bandY (h : f.Sharp s i j) (hj : f.Joined s) :
    Grid 1 (s j) (f.bandY i j) ex ey := by
  by_cases hi : 0 < s j
  · exact h.gridY hi
  constructor
  · intro a b ha hb
    rw [show a = 0 by omega, show b = 0 by omega, hj.y00, hj.y10]
    have he := (h.rim 2 (by decide)).reverse
    rw [show -dir 2 = ex by apply Prod.ext <;> norm_num [ex, dir]] at he
    exact he
  · intro a b ha hb
    omega

theorem bars_of_sharp (h : ∀ i j, f.Sharp s i j) (hj : f.Joined s) : f.Bars s :=
  ⟨fun i j => (h i j).grid, fun i j => (h i j).bandX hj, fun i j => (h i j).bandY hj,
    fun i j => (h i j).bottom, fun i j => (h i j).top, fun i j => (h i j).left,
    fun i j => (h i j).right⟩

end Jammed.Plane.Angular.Frame
