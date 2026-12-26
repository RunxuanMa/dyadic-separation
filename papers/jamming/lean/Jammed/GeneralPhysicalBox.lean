import Jammed.GeneralCore

/-! # Unit-cube radius constraints and the centre-box normalization

At a fixed physical radius r, translate all centres by -r in every
coordinate. To compare weak maxima at different radii, a small contraction
toward the middle of the cube creates the necessary wall clearance.
-/

noncomputable section
namespace Jammed.Physical
open Filter Topology Finset

variable {I A : Type*} [Fintype A] {r s p : ℝ} {x y : I → A → ℝ}

/-- All physical disk or ball constraints in the unit cube. -/
structure Packing (r : ℝ) (x : I → A → ℝ) : Prop where
  walls : ∀ i a, r ≤ x i a ∧ x i a ≤ 1 - r
  pairs : ∀ i j, i ≠ j → (2 * r)^2 ≤ DistSq x i j

/-- Weak local maximality of radius. Feasibility is a separate premise. -/
def LocalMaximum (r : ℝ) (x : I → A → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ s, r < s → ¬ Packing s y

/-- Strict local maximality, with both ball positions and radius recorded. -/
def StrictMaximum (r : ℝ) (x : I → A → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ s, r ≤ s → Packing s y → y = x ∧ s = r

def center (r : ℝ) (x : I → A → ℝ) (i : I) (a : A) : ℝ := x i a - r

def place (r : ℝ) (x : I → A → ℝ) (i : I) (a : A) : ℝ := x i a + r

omit [Fintype A] in
@[simp] theorem center_place (r : ℝ) (x : I → A → ℝ) :
    center r (place r x) = x := by
  funext i a
  simp [center, place]

omit [Fintype A] in
@[simp] theorem place_center (r : ℝ) (x : I → A → ℝ) :
    place r (center r x) = x := by
  funext i a
  simp [center, place]

omit [Fintype A] in
theorem continuous_center (r : ℝ) : Continuous (center (I := I) (A := A) r) := by
  unfold center
  fun_prop

omit [Fintype A] in
theorem continuous_place (r : ℝ) : Continuous (place (I := I) (A := A) r) := by
  unfold place
  fun_prop

@[simp] theorem center_dist (r : ℝ) (x : I → A → ℝ) (i j : I) :
    DistSq (center r x) i j = DistSq x i j := by
  simp [DistSq, center]

theorem packing_iff : Packing r x ↔ Feasible (1 - 2*r) ((2*r)^2) (center r x) := by
  constructor
  · intro h
    constructor
    · intro i a
      have hw := h.walls i a
      unfold center
      constructor <;> linarith
    · intro i j hij
      rw [center_dist]
      exact h.pairs i j hij
  · intro h
    constructor
    · intro i a
      have hw := h.box i a
      unfold center at hw
      constructor <;> linarith
    · intro i j hij
      simpa only [center_dist] using h.sep i j hij

theorem Packing.center_at (h : Packing s x) (hrs : r ≤ s) :
    Feasible (1 - 2*r) ((2*s)^2) (center r x) := by
  constructor
  · intro i a
    have hw := h.walls i a
    unfold center
    constructor <;> linarith
  · intro i j hij
    simpa only [center_dist] using h.pairs i j hij

theorem Packing.weaken (h : Packing s x) (hr : 0 ≤ r) (hrs : r ≤ s) : Packing r x :=
  packing_iff.mpr ((h.center_at hrs).weaken
    (pow_le_pow_left₀ (mul_nonneg zero_le_two hr)
      (mul_le_mul_of_nonneg_left hrs zero_le_two) 2))

private theorem distSq_smul (t : ℝ) (x : I → A → ℝ) (i j : I) :
    DistSq (t • x) i j = t^2 * DistSq x i j := by
  simp only [DistSq, Pi.smul_apply, smul_eq_mul, ← mul_sub, mul_pow, mul_sum]

/-- Strict slack in the pair distances can be turned into an improved physical
radius inside every prescribed open neighborhood of the current tuple. -/
theorem squeeze {U : Set (I → A → ℝ)} (ho : IsOpen U) (hy : place r y ∈ U)
    (hr : r < 1/2) (hp : (2*r)^2 < p) (hf : Feasible (1 - 2*r) p y) :
    ∃ z ∈ U, ∃ s > r, Packing s z := by
  let R (t : ℝ) := r + t * (1/2 - r)
  let Z (t : ℝ) := place (R t) ((1-t) • y)
  have hc : Continuous Z := by
    unfold Z R place
    fun_prop
  have hc₁ : Tendsto Z (𝓝[>] 0) (𝓝 (place r y)) := by
    have h : Z 0 = place r y := by simp [Z, R]
    rw [← h]
    exact (hc.tendsto _).mono_left nhdsWithin_le_nhds
  have hg : Continuous (fun t => (1-t)^2 * p - (2 * R t)^2) := by
    unfold R
    fun_prop
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hgap : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < (1-t)^2 * p - (2 * R t)^2 :=
    ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_const_lt
      (by simpa [R] using hp)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht₀, ht₁, hg', hu⟩ := (hpos.and ((ht.eventually_lt_const zero_lt_one).and
    (hgap.and (hc₁.eventually (ho.eventually_mem hy))))).exists
  refine ⟨Z t, hu, R t, lt_add_of_pos_right _ (mul_pos ht₀ (sub_pos.mpr hr)), ?_⟩
  rw [packing_iff]
  unfold Z
  rw [center_place]
  constructor
  · intro i a
    have ha := hf.box i a
    have hW : 1 - 2 * R t = (1-t) * (1 - 2*r) := by unfold R; ring
    rw [hW]
    exact ⟨mul_nonneg (sub_nonneg.mpr ht₁.le) ha.1,
      mul_le_mul_of_nonneg_left ha.2 (sub_nonneg.mpr ht₁.le)⟩
  · intro i j hij
    rw [distSq_smul]
    exact (sub_pos.mp hg').le.trans
      (mul_le_mul_of_nonneg_left (hf.sep i j hij) (sq_nonneg _))

/-- A weak radius maximum is exactly a weak spacing maximum in the translated
centre box, even if some original wall contacts can be broken. -/
theorem localMaximum_iff (hr : 0 ≤ r) (hW : r < 1/2) :
    LocalMaximum r x ↔ WeakMax (1 - 2*r) ((2*r)^2) (center r x) := by
  constructor
  · intro h
    obtain ⟨U, hu, ho, hx⟩ := eventually_nhds_iff.mp h
    have hp : Tendsto (place r) (𝓝 (center r x)) (𝓝 x) := by
      simpa only [place_center] using (continuous_place r).tendsto (center r x)
    filter_upwards [hp.eventually (ho.eventually_mem hx)] with y hy p hq hf
    obtain ⟨z, hz, s, hs, hf'⟩ := squeeze ho hy hW hq hf
    exact hu z hz s hs hf'
  · intro h
    filter_upwards [((continuous_center r).tendsto x).eventually h] with y hy s hs hf
    have hq : (2*r)^2 < (2*s)^2 :=
      pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hs zero_lt_two)
        (mul_nonneg zero_le_two hr) (by decide)
    exact hy _ hq (hf.center_at hs.le)

end Jammed.Physical
