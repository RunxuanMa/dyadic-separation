import Jammed.LayersLimit
import Jammed.GeneralIsolation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # From the velocity criterion to isolation in the unit cube

This file connects the working and physical coordinates to the generic
isolation theorem. The intervals below use physical radii. No periodic
boundary condition or deformable container enters the definition.
-/

noncomputable section
namespace Jammed.Layers
open Filter Topology

variable {A X : Type} [Fintype A] {P : X → A → ℝ} {l u D : ℝ}

private def translated (l : ℝ) (P : X → A → ℝ) (p : X) (a : A) := P p a - l

private lemma translated_sq (l : ℝ) (P : X → A → ℝ) (p q : X) :
    Jammed.DistSq (translated l P) p q = sqDist (P p) (P q) := by
  simp only [Jammed.DistSq, translated, sub_sub_sub_cancel_right, sqDist]

private lemma translate_packing (hp : Packing l u D P) :
    Jammed.Feasible (u-l) (D^2) (translated l P) := by
  constructor
  · intro p a
    unfold translated
    constructor <;> linarith only [(hp.walls p a).1, (hp.walls p a).2]
  intro p q hpq
  rw [translated_sq]
  exact hp.pairs p q hpq

private lemma translate_rigid (hr : Rigid l u D P) (hd : 0 < D) :
    Jammed.Rigid (u-l) (D^2) (translated l P) := by
  intro v hv
  have h : Motion l u D P v := by
    constructor
    · intro p a he
      apply hv.lo
      exact sub_eq_zero.mpr he
    · intro p a he
      apply hv.hi
      unfold translated
      rw [he]
    intro p q hpq
    have hne : p ≠ q := by
      rintro rfl
      simp [sqDist] at hpq
      exact (sq_pos_of_pos hd).ne hpq
    have he := hv.pair p q hne (by rw [translated_sq]; exact hpq)
    simpa only [Jammed.PairRate, translated, sub_sub_sub_cancel_right] using he
  intro p a
  rw [hr v h]
  rfl

/-- No other feasible labelled centres approach the packing at the same diameter. -/
theorem Rigid.isolated [Finite X] (hr : Rigid l u D P) (hd : 0 < D) :
    ∀ᶠ Y in 𝓝 P, Packing l u D Y → Y = P := by
  have hc : Continuous (translated (X := X) (A := A) l) :=
    continuous_pi fun p => continuous_pi fun a =>
      ((continuous_apply a).comp (continuous_apply p)).sub continuous_const
  have hi := (translate_rigid hr hd).isolated
  filter_upwards [(hc.tendsto P).eventually hi] with Y hY
  intro hp
  have he := hY (translate_packing hp)
  funext p a
  have hh : Y p a - l = P p a - l := congrFun (congrFun he p) a
  linarith only [hh]

/-- The physical, labelled fixed-box formulation, stated directly by isolation. -/
theorem Locked.isolated {d n : ℕ} {r : ℝ} (h : Locked d n r) :
    0 < r ∧ ∃ P : Fin n → Fin d → ℝ, Packing r (1-r) (2*r) P ∧
      ∀ᶠ Y in 𝓝 P, Packing r (1-r) (2*r) Y → Y = P := by
  obtain ⟨hr, P, hp, hv⟩ := h
  exact ⟨hr, P, hp, hv.isolated (by linarith)⟩

/-- Every spectral value obtained by the construction is realised by actual
isolated packings in the physical cube, at strictly interior radii. -/
theorem Spectrum.realise {d : ℕ} {ω φ : ℝ} (h : φ ∈ Spectrum d ω) :
    ∃ (N : ℕ → ℕ) (r : ℕ → ℝ),
      StrictMono N ∧ Tendsto N atTop atTop ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
      (∀ i, Interior d (N i) (r i) ∧ 0 < r i ∧
        ∃ P : Fin (N i) → Fin d → ℝ,
          Packing (r i) (1-r i) (2*r i) P ∧
          ∀ᶠ Y in 𝓝 P, Packing (r i) (1-r i) (2*r i) Y → Y = P) ∧
      Tendsto (fun i => density d (N i) ω (r i)) atTop (𝓝 φ) := by
  obtain ⟨N, r, hm, hN, ha, hr, hp, ht⟩ := h
  exact ⟨N, r, hm, hN, ha, hr, fun i => ⟨(hp i).2, (hp i).1.isolated⟩, ht⟩

/-- The planar statement with the area constant inserted. -/
theorem disks :
    Set.Icc (Real.pi / 4) (Real.pi / (2 * Real.sqrt 3)) ⊆ Spectrum 2 Real.pi :=
  plane_interval Real.pi_pos.le

end Jammed.Layers
