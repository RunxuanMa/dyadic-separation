import Jammed.UniformRatios

/-! # Entropy along sequences of thin strips

The coefficient theorem applies at every interior limiting mean. It
yields positivity along the sequence as well as the logarithmic limit.
-/

noncomputable section
namespace Jammed.Plane.Uniform
open Filter Topology Refinement Jammed.Population Jammed.Population.Entropy

def count (n m p : ℕ) := lowerCount m (extra n m p)

private theorem value_profile {t : ℝ} (ht : 0 < t) :
    value (profile kappa t) = (t^2/2)*Real.log 2 +
      (3*t^2/2)*slotRate (average (profile kappa t)) := by
  have hd : divisor (average (profile kappa t)) = 2/t^2 := by
    rw [divisor,average_profile ht]
    ring
  rw [value,diskRate,hd]
  field_simp

private theorem log_count {n m p : ℕ}
    (hc : 0 < (poly^Board.H m).coeff (extra n m p)) :
    Real.log (count n m p) =
      Board.F m * Real.log 2 + Real.log ((poly^Board.H m).coeff (extra n m p)) - Real.log 8 := by
  rw [count,lowerCount,Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]

variable {n m p : ℕ → ℕ} {t c : ℝ}

theorem Scaling.limit (h : Scaling n m p t)
    (ht : profile kappa t ∈ Set.Ioo lower upper) :
    (∀ᶠ i in atTop, 0 < count (n i) (m i) (p i)) ∧
    Tendsto (fun i => Real.log (count (n i) (m i) (p i)) / n i)
      atTop (𝓝 (value (profile kappa t))) := by
  have hx : average (profile kappa t) ∈ Set.Ioo (0:ℝ) ((7:ℕ):ℝ) := by
    simpa only [Nat.cast_ofNat] using average_inside ht
  obtain ⟨hp,he⟩ := cavity_limit ⟨_,hx⟩ h.many
    (k := fun i => extra (n i) (m i) (p i)) h.weights
  rw [← slot_interior hx] at he
  have hl := ((h.compulsory.mul_const (Real.log 2)).add (h.optional.mul he)).sub
    (tendsto_const_nhds.div_atTop (a := Real.log 8) (tendsto_natCast_atTop_atTop.comp h.large))
  rw [sub_zero,← value_profile h.pos] at hl
  refine ⟨hp.mono fun _ hi => count_positive hi,hl.congr' ?_⟩
  filter_upwards [hp,h.many.eventually (eventually_gt_atTop 0),
    h.large.eventually (eventually_gt_atTop 0)] with i hi hh hn
  rw [Function.comp_apply,log_count hi]
  field_simp

theorem Scaling.exponential (h : Scaling n m p t)
    (ht : profile kappa t ∈ Set.Ioo lower upper) (hc : c < value (profile kappa t)) :
    ∀ᶠ i in atTop, Real.exp (c*n i) ≤ count (n i) (m i) (p i) := by
  obtain ⟨hp,he⟩ := h.limit ht
  filter_upwards [hp,he.eventually_const_le hc,h.large.eventually (eventually_gt_atTop 0)]
    with i hi hh hn
  exact (Real.le_log_iff_exp_le hi).mp ((le_div_iff₀ (by positivity : (0:ℝ) < n i)).mp hh)

end Jammed.Plane.Uniform
