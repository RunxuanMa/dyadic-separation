import Jammed.GeneralPhysicalBox

/-! # Full and partial jamming for physical radii in the unit cube

All contacts are labelled. The strict maxima are locally isolated at fixed
radius. Every weak maximum contains a nonempty strictly maximizing subpacking
in the original positions and at the very same radius.
-/

noncomputable section
namespace Jammed.Physical
open Filter Topology

variable {I A : Type*} [Fintype A] {r s : ℝ} {x y : I → A → ℝ}

/-- Wall-aware graph inclusion, with physical coordinates on both sides. -/
structure Included (r : ℝ) (x : I → A → ℝ) (s : ℝ) (y : I → A → ℝ) : Prop where
  lo : ∀ i a, x i a = r → y i a = s
  hi : ∀ i a, x i a = 1 - r → y i a = 1 - s
  pair : ∀ i j, i ≠ j → DistSq x i j = (2*r)^2 → DistSq y i j = (2*s)^2

theorem Included.activeLE (h : Included r x s y) :
    ActiveLE (1 - 2*r) ((2*r)^2) (center r x) (1 - 2*s) ((2*s)^2) (center s y) := by
  constructor
  · intro i a ha
    exact sub_eq_zero.mpr (h.lo i a (sub_eq_zero.mp ha))
  · intro i a ha
    unfold center at ha ⊢
    linarith only [h.hi i a (by linarith only [ha])]
  · intro i j hij he
    rw [center_dist] at he ⊢
    exact h.pair i j hij he

theorem StrictMaximum.localMaximum (h : StrictMaximum r x) : LocalMaximum r x := by
  filter_upwards [h] with z hz s hs hp
  exact hs.ne' (hz s hs.le hp).2

theorem StrictMaximum.isolated (h : StrictMaximum r x) :
    Isolated (1 - 2*r) ((2*r)^2) (center r x) := by
  have hp : Tendsto (place r) (𝓝 (center r x)) (𝓝 x) := by
    simpa only [place_center] using (continuous_place r).tendsto (center r x)
  filter_upwards [hp.eventually h] with y hy hf
  have hf' : Packing r (place r y) := packing_iff.mpr (by simpa only [center_place] using hf)
  have he := congrArg (center r) (hy r le_rfl hf').1
  simpa only [center_place] using he

variable [Finite I] [Nonempty A]

/-- Local maximality including rattlers, expressed as an original rigid core. -/
theorem localMaximum_iff_core (hx : Packing r x) (hr : 0 ≤ r) (hw : r < 1/2) :
    LocalMaximum r x ↔
      ∃ S : Finset I, Core (1 - 2*r) ((2*r)^2) (center r x) S :=
  (localMaximum_iff hr hw).trans
    (weakMax_iff_exists_core (by linarith only [hw]) (packing_iff.mp hx))

/-- The direction of graph containment controls the order of weak maximum
values. In particular, equal labelled contact tables imply equal radii. -/
theorem LocalMaximum.radius_le (h : LocalMaximum r x) (hx : Packing r x)
    (hr : 0 ≤ r) (hw : r < 1/2) (hs : 0 ≤ s) (hxy : Included r x s y) : r ≤ s := by
  by_contra! hlt
  obtain ⟨S, hS, hR⟩ := (localMaximum_iff_core hx hr hw).mp h
  obtain ⟨k, hk⟩ := hS
  letI : Nonempty S := ⟨⟨k, hk⟩⟩
  have hl := hxy.activeLE.restrict S
  have he := hR.eq_of_activeLE hl (by linarith only [hlt])
    (pow_le_pow_left₀ (mul_nonneg zero_le_two hs)
      (mul_le_mul_of_nonneg_left hlt.le zero_le_two) 2)
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨i, ha⟩ := hR.exists_upper a
  have heq := ha.symm.trans ((congrFun (congrFun he i) a).trans (hl.hi i a ha))
  linarith only [hlt, heq]

theorem same_radius (hx : Packing r x) (hy : Packing s y)
    (hr : 0 ≤ r) (hw : r < 1/2) (hs : 0 ≤ s) (hu : s < 1/2)
    (h : LocalMaximum r x) (g : LocalMaximum s y)
    (hxy : Included r x s y) (hyx : Included s y r x) : r = s :=
  le_antisymm (h.radius_le hx hr hw hs hxy) (g.radius_le hy hs hu hr hyx)

/-- The fixed-box first-order criterion characterizes physical strict maxima. -/
theorem strictMaximum_iff [Nonempty I] (hx : Packing r x) (hr : 0 ≤ r) (hw : r < 1/2) :
    StrictMaximum r x ↔ Rigid (1 - 2*r) ((2*r)^2) (center r x) := by
  constructor
  · exact fun h => h.isolated.rigid (packing_iff.mp hx)
  · intro h
    have hweak := (localMaximum_iff hr hw).mpr (h.weakMax (by linarith only [hw]))
    filter_upwards [((continuous_center r).tendsto x).eventually h.isolated, hweak]
      with y hi hu s hs hf
    have he := hi (packing_iff.mp (hf.weaken hr hs))
    have hy := congrArg (place r) he
    simp only [place_center] at hy
    exact ⟨hy, (hs.eq_or_lt.resolve_right (fun ht => hu s ht hf)).symm⟩

/-- A weak radius maximum is precisely a packing containing a nonempty fully
jammed subpacking at the same physical radius. -/
theorem localMaximum_iff_subpacking (hx : Packing r x) (hr : 0 ≤ r) (hw : r < 1/2) :
    LocalMaximum r x ↔ ∃ S : Finset I, S.Nonempty ∧
      StrictMaximum r (fun i : S => x i) := by
  rw [localMaximum_iff_core hx hr hw]
  apply exists_congr
  intro S
  unfold Core
  apply and_congr_right
  rintro ⟨i, hi⟩
  letI : Nonempty S := ⟨⟨i, hi⟩⟩
  have hf : Packing r (fun i : S => x i) :=
    packing_iff.mpr ((packing_iff.mp hx).restrict S)
  exact (strictMaximum_iff hf hr hw).symm

/-- At a strict maximum the graph also determines the labelled positions.
Weak maximality of the second realization suffices. -/
theorem same_radius_and_centers (hx : Packing r x) (hy : Packing s y)
    (hr : 0 ≤ r) (hw : r < 1/2) (hs : 0 ≤ s) (hu : s < 1/2)
    (h : StrictMaximum r x) (g : LocalMaximum s y)
    (hxy : Included r x s y) (hyx : Included s y r x) : r = s ∧ x = y := by
  obtain rfl := same_radius hx hy hr hw hs hu h.localMaximum g hxy hyx
  have he := (h.isolated.rigid (packing_iff.mp hx)).eq_of_activeLE hxy.activeLE le_rfl le_rfl
  exact ⟨rfl, by simpa only [place_center] using congrArg (place r) he⟩

end Jammed.Physical
