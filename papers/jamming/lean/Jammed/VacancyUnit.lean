import Jammed.VacancyGeometry
import Jammed.LayersPhysical

/-! # Unit-cube vacancies in physical coordinates -/

noncomputable section
namespace Jammed.Vacancy
open Finset

variable {d m n : ℕ} {D : Finset (Point d)}

def factor : ℝ := (Real.sqrt 2)⁻¹

theorem factor_pos : 0 < factor := by unfold factor; positivity

theorem factor_sq : factor^2 * 2 = 1 := by
  rw [factor, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

def radius (m : ℕ) := Layers.radius (factor * m)

theorem radius_eq (m : ℕ) :
    radius m = Real.sqrt 2 / (2 * (m + Real.sqrt 2)) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  unfold radius Layers.radius factor
  field_simp

theorem radius_pos (m : ℕ) : 0 < radius m :=
  Layers.radius_pos (mul_nonneg factor_pos.le (Nat.cast_nonneg _))

theorem radius_strict : StrictAnti radius := by
  intro m k h
  apply Layers.radius_decreases (mul_nonneg factor_pos.le (Nat.cast_nonneg _))
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) factor_pos

/-- The common unit-cube map for all choices at a fixed side length. -/
def place (m : ℕ) (p : Fin d → ℝ) (i : Fin d) : ℝ :=
  2 * radius m * (factor * p i) + radius m

theorem place_injective (m : ℕ) : Function.Injective (place (d := d) m) := by
  intro p q hpq
  funext i
  have hr : 0 < 2 * radius m := mul_pos (by norm_num) (radius_pos m)
  exact mul_left_cancel₀ factor_pos.ne'
    (mul_left_cancel₀ hr.ne' (add_right_cancel (congrFun hpq i)))

section Rescale
variable {I : Type} {P : I → Fin d → ℝ}

private def scaled (P : I → Fin d → ℝ) (p : I) (i : Fin d) := factor * P p i

private theorem dist_scaled (p q : I) :
    Layers.sqDist (scaled P p) (scaled P q) = factor^2 * Jammed.DistSq P p q := by
  simp only [Layers.sqDist, scaled, ← mul_sub, mul_pow, Jammed.DistSq, mul_sum]

private theorem scaled_packing (h : Jammed.Feasible m 2 P) :
    Layers.Packing 0 (factor*m) 1 (scaled P) := by
  constructor
  · intro p i
    have hb := h.box p i
    exact ⟨mul_nonneg factor_pos.le hb.1, mul_le_mul_of_nonneg_left hb.2 factor_pos.le⟩
  intro p q hpq
  rw [dist_scaled, one_pow]
  exact factor_sq.ge.trans (mul_le_mul_of_nonneg_left (h.sep _ _ hpq) (sq_nonneg _))

private theorem scaled_rigid (h : Jammed.Rigid m 2 P) :
    Layers.Rigid 0 (factor*m) 1 (scaled P) := by
  intro v hv
  apply h.eq_zero
  constructor
  · intro p a he
    apply hv.lo
    simp only [scaled, he, mul_zero]
  · intro p a he
    apply hv.hi
    rw [scaled, he]
  intro p q _ he
  have hr := hv.edge p q (by rw [dist_scaled, he, factor_sq, one_pow])
  apply nonneg_of_mul_nonneg_right _ factor_pos
  simpa only [scaled, ← mul_sub, mul_assoc, Jammed.PairRate, mul_sum] using hr

theorem physical (hf : Jammed.Feasible m 2 P) (hr : Jammed.Rigid m 2 P) :
    Layers.Packing (radius m) (1 - radius m) (2*radius m) (place m ∘ P) ∧
      Layers.Rigid (radius m) (1 - radius m) (2*radius m) (place m ∘ P) := by
  have hh := mul_nonneg factor_pos.le (Nat.cast_nonneg (α := ℝ) m)
  exact ⟨(scaled_packing hf).normalize hh, (scaled_rigid hr).normalize hh⟩

end Rescale

def position (m : ℕ) (p : Point d) := place m (fun i => (p i:ℝ))

theorem position_injective (m : ℕ) : Function.Injective (position (d := d) m) := by
  intro p q hpq
  funext i
  exact Int.cast_injective (congrFun (place_injective m hpq) i)

theorem physical_grid (hd : 3 ≤ d) (hm : 1 ≤ m) (C : Independent m D) :
    let P := fun p : Site m D => position m p.val
    Layers.Packing (radius m) (1 - radius m) (2*radius m) P ∧
      Layers.Rigid (radius m) (1 - radius m) (2*radius m) P :=
  physical (feasible m D) (rigid hd hm C)

/-- Centre set with the labels removed. -/
def configuration (m : ℕ) (D : Finset (Point d)) : Finset (Fin d → ℝ) :=
  (full d m \ D).image (position m)

/-- The finite set can be labelled as a rigid packing with exactly `n` sites. -/
def Realises (n : ℕ) (r : ℝ) (X : Finset (Fin d → ℝ)) : Prop :=
  ∃ P : Fin n → Fin d → ℝ, univ.image P = X ∧
    Layers.Packing r (1-r) (2*r) P ∧ Layers.Rigid r (1-r) (2*r) P

theorem realises_image {I : Type} {T : Finset I} {P : I → Fin d → ℝ}
    (hf : Jammed.Feasible m 2 (fun x : T => P x.val))
    (hr : Jammed.Rigid m 2 (fun x : T => P x.val)) (hc : T.card = n) :
    Realises n (radius m) (T.image (place m ∘ P)) := by
  classical
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans hc)).symm
  let Y (p : T) := place m (P p.val)
  obtain ⟨hp,hv⟩ := physical hf hr
  refine ⟨Y ∘ e, ?_, hp.relabel e.toEmbedding (Equiv.refl _), hv.relabel e (Equiv.refl _)⟩
  ext y
  rw [mem_image, mem_image]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact ⟨(e i).val, (e i).property, rfl⟩
  rintro ⟨p, hp', rfl⟩
  exact ⟨e.symm ⟨p, hp'⟩, mem_univ _, by simp [Y]⟩

theorem configuration_realises (hd : 3 ≤ d) (hm : 1 ≤ m) (C : Independent m D)
    (hc : (full d m \ D).card = n) : Realises n (radius m) (configuration m D) :=
  realises_image (P := fun p : Point d => fun i => (p i:ℝ)) (feasible m D)
    (rigid hd hm C) hc

theorem Realises.locked {r : ℝ} {X : Finset (Fin d → ℝ)} (hX : Realises n r X)
    (hr : 0 < r) : Layers.Locked d n r := by
  obtain ⟨P, _, hp, hv⟩ := hX
  exact ⟨hr, P, hp, hv⟩

theorem Realises.strict {r : ℝ} {X : Finset (Fin d → ℝ)} (hX : Realises n r X)
    (hr : 0 < r) (hi : Layers.Interior d n r) (hd : 0 < d) (hn : 0 < n) :
    ∃ P : Fin n → Fin d → ℝ, univ.image P = X ∧
      Physical.Packing r P ∧ Physical.StrictMaximum r P := by
  obtain ⟨P, he, hp, hv⟩ := hX
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact ⟨P, he, hp.physical, hv.strict hp hr (hi.lt_half hd hn)⟩

end Jammed.Vacancy
