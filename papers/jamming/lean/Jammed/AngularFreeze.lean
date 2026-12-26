import Jammed.AngularTracks
import Jammed.AngularIncidences

/-! # From local bars to a constant velocity on every occupied site -/

noncomputable section
namespace Jammed.Plane.Angular.Net

/-- Only the specified grids, strips and filled wheels are required.
No condition is placed on additional contacts. -/
structure Local (d : Net) (V : Pt → Pt) : Prop where
  frame : (d.sample V).Bars d.s
  wheels : ∀ i j, d.full i j →
    Wheel ((d.sample V).rim i j) (fun k => V (d.tip i j k)) (V (d.centre i j)) (d.phase i j)

/-- Two independent normal conditions at the rim through the origin.
For c₀ = 0 these are the u = v and u = -v walls. -/
structure Normals (d : Net) (V : Pt → Pt) : Prop where
  positive : (V (d.rim 0 0 1)).1 = (V (d.rim 0 0 1)).2
  negative : (V (d.rim 0 0 10)).1 = -(V (d.rim 0 0 10)).2

variable {d : Net} {V : Pt → Pt} {n : ℕ}

theorem UnitBars.localBars (h : d.UnitBars V) (hp : d.Pitch) (hb : d.Phases) :
    d.Local V := ⟨h.bars hp, h.wheel hb⟩

theorem Local.freeze (h : d.Local V) (hp : d.Pitch) (hc : Covering d.full)
    (hn : 0 < n) (he : V (d.rim n n 1) = V (d.rim 0 0 1)) :
    (d.sample V).rates.Flat 0 0 ∧ ∀ ⦃x⦄, d.Site x → V x = V (d.rim 0 0 1) := by
  have hj := hp.joined V
  have ht := h.frame.tracks hj
  have hs := h.frame.spans hj
  have hf (i j : ℤ) (hi : d.full i j) := (h.wheels i j hi).alternates (ht i j)
  obtain ⟨hz,hr⟩ := angular_freeze ht hs hc hf hn he
  refine ⟨hz, ?_⟩
  have hw (i j : ℤ) (hi : d.full i j) := (h.wheels i j hi).fixed (ht i j)
    (fun k hk => by rw [hz.atRim _ _ hk, ite_self]) (hr i j)
  intro x hx
  cases hx with
  | rim i j hk => exact hr i j _ hk
  | patch i j ha hb => exact (h.frame.fixed hj hz i j _ _).1 ha hb
  | bandX i j ha hb => exact (h.frame.fixed hj hz i j _ _).2.1 ha hb
  | bandY i j ha hb => exact (h.frame.fixed hj hz i j _ _).2.2 ha hb
  | centre i j hi => exact (hw i j hi).1
  | tip i j hi hk hb => exact (hw i j hi).2 _ hk hb

/-- The fixed-wall angular theorem, in diameter-one coordinates. -/
theorem Local.zero (h : d.Local V) (hp : d.Pitch) (hc : Covering d.full)
    (hn : 0 < n) (he : V (d.rim n n 1) = V (d.rim 0 0 1)) (hw : d.Normals V) :
    ∀ ⦃x⦄, d.Site x → V x = 0 := by
  have eq := (h.freeze hp hc hn he).2
  have h₁ := hw.positive
  have h₂ := hw.negative
  rw [eq (.rim 0 0 (show 10 < 12 by decide))] at h₂
  intro x hx
  rw [eq hx]
  apply Prod.ext <;> simp only [Prod.fst_zero, Prod.snd_zero] <;> linarith only [h₁, h₂]

theorem UnitBars.zero (h : d.UnitBars V) (hp : d.Pitch) (hb : d.Phases)
    (hc : Covering d.full) (hn : 0 < n) (he : V (d.rim n n 1) = V (d.rim 0 0 1))
    (hw : d.Normals V) : ∀ ⦃x⦄, d.Site x → V x = 0 :=
  (h.localBars hp hb).zero hp hc hn he hw

end Jammed.Plane.Angular.Net
