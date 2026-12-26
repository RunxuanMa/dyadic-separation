import Jammed.Layers
import Jammed.GeneralPhysical

/-! # Physical strict local maxima for the shifted arrays and their limits -/

noncomputable section
namespace Jammed.Layers
open Filter Topology

variable {A X : Type} [Fintype A] {P : X → A → ℝ} {r : ℝ}

theorem Packing.physical (hp : Packing r (1-r) (2*r) P) : Physical.Packing r P :=
  ⟨hp.walls, hp.pairs⟩

/-- Local uniqueness at fixed physical radius also gives strict local
maximality of radius, with all the labelled centres retained. -/
theorem Rigid.strict [Nonempty A] [Finite X] [Nonempty X]
    (hv : Rigid r (1-r) (2*r) P) (hp : Packing r (1-r) (2*r) P)
    (hr : 0 < r) (hu : r < 1/2) : Physical.StrictMaximum r P := by
  apply (Physical.strictMaximum_iff hp.physical hr.le hu).mpr
  apply Jammed.Isolated.rigid _ (Physical.packing_iff.mp hp.physical)
  have hc : Tendsto (Physical.place r) (𝓝 (Physical.center r P)) (𝓝 P) := by
    simpa only [Physical.place_center] using
      (Physical.continuous_place r).tendsto (Physical.center r P)
  filter_upwards [hc.eventually (hv.isolated (by linarith))] with y hy hf
  have h : Physical.Packing r (Physical.place r y) := Physical.packing_iff.mpr
    (by simpa only [Physical.center_place] using hf)
  have he := congrArg (Physical.center r) (hy ⟨h.walls, h.pairs⟩)
  simpa only [Physical.center_place] using he

variable {d n : ℕ}

theorem Interior.lt_half (hi : Interior d n r) (hd : 0 < d) (hn : 0 < n) : r < 1/2 := by
  obtain ⟨R, hR, P, hp⟩ := hi
  have hb := hp.walls ⟨0,hn⟩ ⟨0,hd⟩
  linarith

theorem Locked.strict (h : Locked d n r) (hi : Interior d n r) (hd : 0 < d) (hn : 0 < n) :
    ∃ P : Fin n → Fin d → ℝ, Physical.Packing r P ∧ Physical.StrictMaximum r P := by
  obtain ⟨hr, P, hp, hv⟩ := h
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  exact ⟨P, hp.physical, hv.strict hp hr (hi.lt_half hd hn)⟩

/-- Packed, strictly maximizing configurations at strictly interior radii
for all sufficiently late terms of a strictly increasing population sequence. -/
theorem Spectrum.strict {ω φ : ℝ} (h : φ ∈ Spectrum d ω) (hd : 0 < d) :
    ∃ (N : ℕ → ℕ) (r : ℕ → ℝ),
      StrictMono N ∧ Tendsto N atTop atTop ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ᶠ i in atTop, Interior d (N i) (r i) ∧ 0 < r i ∧
        ∃ P : Fin (N i) → Fin d → ℝ,
          Physical.Packing (r i) P ∧ Physical.StrictMaximum (r i) P) ∧
      Tendsto (fun i => density d (N i) ω (r i)) atTop (𝓝 φ) := by
  obtain ⟨N, r, hm, hN, ha, hr, hp, ht⟩ := h
  refine ⟨N, r, hm, hN, ha, hr, ?_, ht⟩
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
  exact ⟨(hp i).2, (hp i).1.1, (hp i).1.strict (hp i).2 hd hi⟩

end Jammed.Layers
