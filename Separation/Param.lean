import Separation.Envelope

/-!
# Returning from squared separation to ordinary separation

For a positive base spacing s, an ordinary increment h corresponds to
a squared increment (s+h)^2-s^2 = 2*s*h+h^2. The power is preserved
and a leading coefficient of order q is multiplied by (2*s)^q.
-/

namespace Separation

open Filter Topology

theorem squared_increment_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun h : ℝ => 2*s*h+h^2) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using (ht.const_mul (2*s)).add (ht.pow 2)
  · have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    filter_upwards [hp] with h hh
    exact show 0 < 2*s*h+h^2 by positivity

/-- The two-sided order survives the change of parameter at any positive spacing. -/
theorem TwoSided.distance {f : ℝ → ℝ} {q s : ℝ} (hf : TwoSided f q)
    (hs : 0 < s) (hq : 0 < q) :
    TwoSided (fun h => f (2*s*h+h^2)) q := by
  obtain ⟨a, b, ha, hb, bounds⟩ := hf
  refine ⟨a * (2*s)^q, b * (2*s+1)^q, by positivity, by positivity, ?_⟩
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hp, ht.eventually_lt_const one_pos,
    (squared_increment_tendsto hs).eventually bounds] with h hh h1 hbounds
  obtain ⟨lo, hi⟩ := hbounds
  have factor : 2*s*h+h^2 = (2*s+h)*h := by ring
  have h₂ : 0 < 2*s := by positivity
  have h₃ : 0 < 2*s+h := by positivity
  have powers : (2*s*h+h^2)^q = (2*s+h)^q * h^q := by
    rw [factor, Real.mul_rpow h₃.le hh.le]
  rw [powers] at lo hi
  have pos := (Real.rpow_pos_of_pos hh q).le
  constructor
  · rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow h₂.le (le_add_of_nonneg_right hh.le) hq.le) pos) ha.le) lo
  · rw [mul_assoc b]
    exact hi.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow h₃.le (add_le_add_left h1.le (2*s)) hq.le) pos) hb.le)

/-- A finite limit at the predicted scale has a strictly positive coefficient. -/
theorem TwoSided.coefficient_pos {f : ℝ → ℝ} {q a : ℝ} (hf : TwoSided f q)
    (ht : Tendsto (fun h : ℝ => f h / h^q) (𝓝[>] 0) (𝓝 a)) : 0 < a := by
  obtain ⟨b, _, hb, _, bounds⟩ := hf
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  apply hb.trans_le
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [hp, bounds] with h hh hbounds
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hh _)).mpr hbounds.1

/-- Any nonzero leading coefficient in ordinary separation must be positive,
and its exponent agrees with the squared-separation exponent. -/
theorem TwoSided.distance_leading {f : ℝ → ℝ} {p q s a : ℝ} (hf : TwoSided f q)
    (hs : 0 < s) (hq : 0 < q) (ha : a ≠ 0)
    (ht : Tendsto (fun h : ℝ => f (2*s*h+h^2) / h^p) (𝓝[>] 0) (𝓝 a)) :
    0 < a ∧ p = q := by
  have H := hf.distance hs hq
  have pos : 0 < a := by
    obtain ⟨b, _, hb, _, bounds⟩ := H
    have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    refine lt_of_le_of_ne (le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_) ha.symm
    filter_upwards [hp, bounds] with h hh hbounds
    exact div_nonneg ((mul_pos hb (Real.rpow_pos_of_pos hh _)).le.trans hbounds.1)
      (Real.rpow_pos_of_pos hh _).le
  exact ⟨pos, H.leading pos ht⟩

/-- Exact conversion of the coefficient when the squared-parameter limit exists. -/
theorem distance_limit {f : ℝ → ℝ} {q s a : ℝ} (hs : 0 < s) (hq : 0 < q)
    (ht : Tendsto (fun u : ℝ => f u / u^q) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun h : ℝ => f (2*s*h+h^2) / h^q) (𝓝[>] 0) (𝓝 (a * (2*s)^q)) := by
  have h₀ : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have aff : Tendsto (fun h : ℝ => 2*s+h) (𝓝[>] 0) (𝓝 (2*s)) := by
    simpa using h₀.const_add (2*s)
  have pow := ((Real.continuous_rpow_const hq.le).tendsto (2*s)).comp aff
  refine ((ht.comp (squared_increment_tendsto hs)).mul pow).congr' ?_
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  filter_upwards [hp] with h hh
  change f (2*s*h+h^2) / (2*s*h+h^2)^q * (2*s+h)^q = f (2*s*h+h^2) / h^q
  have pos : 0 < 2*s+h := by positivity
  have powers : (2*s*h+h^2)^q = h^q * (2*s+h)^q := by
    rw [show 2*s*h+h^2 = h*(2*s+h) by ring, Real.mul_rpow hh.le pos.le]
  rw [powers, div_mul_eq_div_div, div_mul_cancel₀ _ (Real.rpow_pos_of_pos pos q).ne']

end Separation
