import Jammed.RefinementGrid

/-! # Linear cardinality and reciprocal-population mesh

The denominator lies between ε√n/4 and ε√n. The estimate is uniform
over the entire closed target interval in normalized coordinates.
-/

noncomputable section
namespace Jammed.Plane.Refinement
open Filter

theorem uniform_grid {u v ε : ℝ} (hε : 0 < ε) (heu : ε < u) (huv : u < v) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ K : Finset ℕ, ∃ f : ℕ → Pair,
      (v-u)*ε/16*n ≤ (K.card:ℝ) ∧
      Set.InjOn (fun k => side (f k)) (↑K : Set ℕ) ∧
      (∀ k ∈ K, ((f k).2:ℝ) ≤ ε*Real.sqrt n ∧
        coord q (Real.sqrt n) (f k) ∈ Set.Icc u v) ∧
      ∀ t ∈ Set.Icc u v, ∃ k ∈ K, |coord q (Real.sqrt n) (f k) - t| ≤ (12/ε)/n := by
  have hw : 0 < v-u := sub_pos.mpr huv
  filter_upwards [eventually_ge_atTop 1, Population.eventually_sqrt_mul hε 1,
    Population.eventually_sqrt_mul (sub_pos.mpr heu) q,
    Population.eventually_slack (show 0 < (v-u)*ε/4 by positivity)
      (by norm_num : (0:ℝ) ≤ 3) 0] with n hn hscale hx hwide
  have hs : 0 < Real.sqrt n := by positivity
  obtain ⟨e,D,h,h₁,h₂⟩ := scale hscale
  have hd : 0 < (D:ℝ) := by exact_mod_cast h.pos
  have hlow : ε*n ≤ 4*D*Real.sqrt n := by
    have hm := mul_le_mul_of_nonneg_right h₂.le hs.le
    rwa [mul_assoc ε,← sq,Real.sq_sqrt (Nat.cast_nonneg _)] at hm
  have hprod := mul_le_mul_of_nonneg_left hlow hw.le
  have hwidth : 3 ≤ (v-u)*D*Real.sqrt n := by linarith only [hprod,hwide]
  obtain ⟨K,f,hcard,hinj,hmem,hcov⟩ := h.grid q hs (by linarith only [h₁,hx]) hwidth
  refine ⟨K,f,by linarith only [hprod,hcard],hinj,?_,?_⟩
  · intro k hk
    obtain ⟨hp,ht⟩ := hmem k hk
    exact ⟨(Nat.cast_le.mpr hp.le).trans h₁,ht⟩
  · intro t ht
    obtain ⟨k,hk,hb⟩ := hcov t ht
    refine ⟨k,hk,hb.trans ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity),div_mul_eq_mul_div,le_div_iff₀ hε]
    linarith only [hlow]

end Jammed.Plane.Refinement
