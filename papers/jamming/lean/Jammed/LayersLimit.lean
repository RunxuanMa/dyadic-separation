import Jammed.LayersRoom
import Jammed.LayersDensity
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Closed intervals in the spectrum of interior fully locked grids

The spectrum here is expressed by the zero-cone criterion. Each sequence
has strictly increasing populations and strictly decreasing radii. The
integer lag ensures strict room at every term, including endpoint sequences.
-/

noncomputable section
namespace Jammed.Layers
open Filter Topology

variable {t s w : ℕ} {q Q ω : ℝ} {E : Fin s → Finset (Fin t)}

/-- Limits along subsequences of populations without any movable sites. -/
def Spectrum (d : ℕ) (ω : ℝ) : Set ℝ :=
  {φ | ∃ (N : ℕ → ℕ) (r : ℕ → ℝ),
    StrictMono N ∧ Tendsto N atTop atTop ∧ StrictAnti r ∧ Tendsto r atTop (𝓝 0) ∧
    (∀ i, Locked d (N i) (r i) ∧ Interior d (N i) (r i)) ∧
    Tendsto (fun i => density d (N i) ω (r i)) atTop (𝓝 φ)}

private lemma radii_zero {m k : ℕ → ℕ} {δ h : ℕ → ℝ}
    (hm : StrictMono m) (H : ∀ i, Shape w (m i) (k i) (δ i) (h i)) :
    Tendsto (fun i => radius ((m i:ℝ)+δ i)) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => (m i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm.tendsto_atTop
  have hu : Tendsto (fun i => 2*((m i:ℝ)+δ i+1)) atTop atTop :=
    tendsto_atTop_mono (fun i => by linarith [(H i).dpos, Nat.cast_nonneg (α := ℝ) (m i)]) ht
  exact tendsto_const_nhds.div_atTop hu

/-- A grid sequence for every aspect ratio up to and including the cap. -/
theorem grid_limit (C : Cover E w) (B : Cap w Q) (hq : 1 ≤ q) (hq' : q ≤ Q)
    (hω : 0 ≤ ω) : ω / 2^(t+s) * q^s ∈ Spectrum (t+s) ω := by
  let m (i : ℕ) := 64*t+i
  let k (i : ℕ) := gaps q (m i) (8*t)
  have ht := C.horizontal
  have mh (i : ℕ) : 64*t ≤ m i := Nat.le_add_right _ _
  have ml (i : ℕ) : 7 ≤ m i := by have := mh i; omega
  have mm : StrictMono m := fun _ _ hij => Nat.add_lt_add_left hij _
  have km : Monotone k := (gaps_mono hq (8*t)).comp mm.monotone
  choose δ h H using fun i => grid_shape B (ml i) hq hq' (8*t)
  let N (i : ℕ) := (m i+1)^t * (k i+1)^s
  let r (i : ℕ) := radius ((m i:ℝ)+δ i)
  have hN : StrictMono N := by
    intro i j hij
    exact Nat.mul_lt_mul_of_lt_of_le
      (Nat.pow_lt_pow_left (Nat.succ_lt_succ (mm hij)) ht.ne')
      (Nat.pow_le_pow_left (Nat.succ_le_succ (km hij.le)) s) (by positivity)
  have hr : StrictAnti r := by
    intro i j hij
    have he : (m i:ℝ)+1 ≤ m j := by exact_mod_cast mm hij
    apply radius_decreases (H i).side_nonneg
    linarith only [he, (H i).dlt, (H j).dpos]
  have hz : Tendsto r atTop (𝓝 0) := radii_zero mm H
  refine ⟨N, r, hN, hN.tendsto_atTop, hr, hz,
    fun i => ⟨unit_grid C (H i), grid_interior C B (mh i) hq hq' (H i)⟩, ?_⟩
  have hb := hz.const_mul (ω * (t+(s:ℝ)) * (((8*t:ℕ):ℝ)+3))
  rw [mul_zero] at hb
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hb
  intro i
  rw [Real.dist_eq]
  exact density_error t s B (ml i) hq hq' (H i) hω

/-- A continuous range of limiting densities, with both endpoints included. -/
theorem cover_interval (C : Cover E w) (B : Cap w Q) (hω : 0 ≤ ω) :
    Set.Icc (ω / 2^(t+s)) (ω / 2^(t+s) * Q^s) ⊆ Spectrum (t+s) ω := by
  intro φ hφ
  let f (x : ℝ) := ω / 2^(t+s) * x^s
  have hf : Continuous f := continuous_const.mul (continuous_id'.pow s)
  have hφ' : φ ∈ Set.Icc (f 1) (f Q) := by simpa [f] using hφ
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc B.one hf.continuousOn hφ'
  rw [← he]
  exact grid_limit C B hq.1 hq.2 hω

/-- The planar interval, with `ω` specialized to π for disks. -/
theorem plane_interval (hω : 0 ≤ ω) :
    Set.Icc (ω/4) (ω / (2 * Real.sqrt 3)) ⊆ Spectrum 2 ω := by
  have h := cover_interval (one_axis (t := 1) (by decide)) cap_one hω
  have he : ω / 2^(1+1) * (2 / Real.sqrt 3)^1 = ω / (2 * Real.sqrt 3) := by
    have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    field_simp
  rw [he] at h
  norm_num at h
  exact h

/-- The single vertical axis already supplies a uniform interval in every dimension. -/
theorem all_dimensions {d : ℕ} (hd : 2 ≤ d) (hω : 0 ≤ ω) :
    Set.Icc (ω / 2^d) (ω / 2^d * (2 / Real.sqrt 3)) ⊆ Spectrum d ω := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hu : 0 < u := by omega
  simpa only [pow_one] using cover_interval (one_axis hu) (cap_baseline hu) hω

theorem single_high (ht : 3 ≤ t) (hω : 0 ≤ ω) :
    Set.Icc (ω / 2^(t+1)) (ω / 2^(t+1) * 2) ⊆ Spectrum (t+1) ω := by
  simpa only [pow_one] using
    cover_interval (one_axis (show 0 < t by omega)) (cap_many ht) hω

/-- The repeated two-coordinate mask. -/
theorem pair_interval (hs : 0 < s) (hω : 0 ≤ ω) :
    Set.Icc (ω / 2^(2+s)) (ω / 2^(2+s) * (Real.sqrt 2)^s) ⊆ Spectrum (2+s) ω :=
  cover_interval (repeated_pair hs) cap_two hω

/-- Any family of distinct covering triples gives a factor of two per vertical axis. -/
theorem triples_interval (hs : 0 < s)
    (hw : ∀ b, (E b).card = 3) (hc : ∀ a, ∃ b, a ∈ E b) (hi : Function.Injective E)
    (hω : 0 ≤ ω) : Set.Icc (ω / 2^(t+s)) (ω / 2^t) ⊆ Spectrum (t+s) ω := by
  have hh := cover_interval (triples hs hw hc hi) (cap_many le_rfl) hω
  have he : ω / 2^(t+s) * 2^s = ω / 2^t := by rw [pow_add]; field_simp
  rwa [he] at hh

/-- Four complementary triples in dimension eight. -/
theorem eight_interval (hω : 0 ≤ ω) :
    Set.Icc (ω / 256) (ω / 16) ⊆ Spectrum 8 ω := by
  have hh := cover_interval octet_cover (cap_many le_rfl) hω
  have he : ω / 2^(4+4) * 2^4 = ω / 16 := by ring
  rw [he] at hh
  norm_num at hh
  exact hh

end Jammed.Layers
