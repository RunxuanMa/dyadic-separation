import Jammed.AngularTorus
import Jammed.AngularDivergence
import Jammed.AngularWheelStress
import Jammed.AngularWeakGeometry

/-! # From periodic one-sided struts to fixed-wall rigidity

The common period is needed for the frame only. The full wheels are
handled after all frame bars have been shown to preserve length.
-/

noncomputable section
namespace Jammed.Plane.Angular.Net

variable {d : Net} {V : Pt → Pt} {n : ℕ}

namespace Periodic

theorem rimX (hv : d.Periodic n V) (i j : ℤ) :
    (d.sample V).rim (i+n) j = (d.sample V).rim i j := by
  obtain ⟨U,hc,hx,_⟩ := hv.shift
  funext k
  change V (d.rim (i+n) j k) = V (d.rim i j k)
  have e : d.rim (i+n) j k = d.rim i j k + (U,0) := by
    apply Prod.ext <;> simp [rim, centre, hc, add_right_comm]
  rw [e, hx]

theorem rimY (hv : d.Periodic n V) (i j : ℤ) :
    (d.sample V).rim i (j+n) = (d.sample V).rim i j := by
  obtain ⟨U,hc,_,hy⟩ := hv.shift
  funext k
  change V (d.rim i (j+n) k) = V (d.rim i j k)
  have e : d.rim i (j+n) k = d.rim i j k + (0,U) := by
    apply Prod.ext <;> simp [rim, centre, hc, add_right_comm]
  rw [e, hy]

theorem sideX (hv : d.Periodic n V) (i j : ℤ) :
    (d.sample V).sideX d.s (i+n) j = (d.sample V).sideX d.s i j := by
  obtain ⟨U,hc,hx,_⟩ := hv.shift
  have h : (d.sample V).bandY (i+n) j = (d.sample V).bandY i j := by
    funext a b
    change V (d.bandY (i+n) j a b) = V (d.bandY i j a b)
    have e : d.bandY (i+n) j a b = d.bandY i j a b + (U,0) := by
      apply Prod.ext <;> simp [bandY, hc]
      ring
    rw [e, hx]
  unfold Frame.sideX
  rw [h, hv.rimX]

theorem sideY (hv : d.Periodic n V) (i j : ℤ) :
    (d.sample V).sideY d.s i (j+n) = (d.sample V).sideY d.s i j := by
  obtain ⟨U,hc,_,hy⟩ := hv.shift
  have h : (d.sample V).bandX i (j+n) = (d.sample V).bandX i j := by
    funext a b
    change V (d.bandX i (j+n) a b) = V (d.bandX i j a b)
    have e : d.bandX i (j+n) a b = d.bandX i j a b + (0,U) := by
      apply Prod.ext <;> simp [bandX, hc]
      ring
    rw [e, hy]
  unfold Frame.sideY
  rw [h, hv.rimY, hv.rimY]

theorem diagonal (hv : d.Periodic n V) : V (d.rim n n 1) = V (d.rim 0 0 1) := by
  have e : (d.sample V).rim (0+n) (0+n) = (d.sample V).rim 0 0 := by
    rw [hv.rimX, hv.rimY]
  rw [zero_add] at e
  exact congrFun e 1

end Periodic

theorem UnitStruts.sharp (h : d.UnitStruts V) (hp : d.Pitch)
    (hn : 0 < n) (hv : d.Periodic n V) (i j : ℤ) : (d.sample V).Sharp d.s i j := by
  apply Tight.divergence hn hv.sideX hv.sideY _ i j
  intro a b
  rw [← (hp.joined V).divergence]
  exact (h.frame hp).tight (h.rimEdges a b)

theorem UnitStruts.localBars (h : d.UnitStruts V) (hp : d.Pitch) (hb : d.Phases)
    (hn : 0 < n) (hv : d.Periodic n V) : d.Local V := by
  have hs := h.sharp hp hn hv
  exact ⟨Frame.bars_of_sharp hs (hp.joined V),
    fun i j hi => (h.wheel hb i j hi).bars (hs i j).rim⟩

/-- All occupied velocities vanish. This input uses only nonnegative
contact derivatives, periodicity and the two origin-wall conditions. -/
theorem UnitStruts.zero (h : d.UnitStruts V) (hp : d.Pitch) (hb : d.Phases)
    (hc : Covering d.full) (hn : 0 < n) (hv : d.Periodic n V) (hw : d.Normals V) :
    ∀ ⦃x⦄, d.Site x → V x = 0 :=
  (h.localBars hp hb hn hv).zero hp hc hn hv.diagonal hw

end Jammed.Plane.Angular.Net
