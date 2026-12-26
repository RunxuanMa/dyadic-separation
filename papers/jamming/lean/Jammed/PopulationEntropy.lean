import Jammed.PopulationCorrections

/-! # Exact coefficient entropy at a tilted mean

Word lengths n and target weights k may follow arbitrary sequences.
The padding argument treats every sequence with k/n tending to the
interior tilted mean, including sequences with unbounded deviations
from that mean times n.
-/

noncomputable section
namespace Jammed.Population.Entropy
open Filter Topology Slots

variable {α : Type*} [Fintype α] {w : α → ℕ} {Q B : ℕ} {θ : ℝ}
  {ι : Type*} {l : Filter ι} {n k : ι → ℕ}

private theorem constant_ratio (hn : Tendsto n l atTop) (c : ℝ) :
    Tendsto (fun i => c / (n i:ℝ)) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)

theorem tolerance_ratio (hn : Tendsto n l atTop) :
    Tendsto (fun i => tolerance w θ (n i) / n i) l (𝓝 0) := by
  have hs := ((constant_ratio hn (2*spread w θ)).add
    ((constant_ratio hn 1).mul (constant_ratio hn 1))).sqrt
  rw [zero_mul,zero_add,Real.sqrt_zero] at hs
  refine hs.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < (n i:ℝ) := by exact_mod_cast hi
  have hv := spread_nonneg w θ
  rw [show 2*spread w θ/n i + (1:ℝ)/n i*(1/n i) =
    (2*n i*spread w θ+1)/(n i:ℝ)^2 by field_simp,Real.sqrt_div (by positivity),
    Real.sqrt_sq hp.le]
  rfl

theorem reserve_ratio (hm : 0 < slope w θ) (hm' : slope w θ < Q)
    (hn : Tendsto n l atTop) (hk : Tendsto (fun i => (k i:ℝ) / n i) l (𝓝 (slope w θ))) :
    Tendsto (fun i => (reserve w θ Q B (n i) (k i):ℝ)/n i) l (𝓝 0) := by
  let a := min (slope w θ) (Q-slope w θ)
  have ha : 0 < a := lt_min hm (sub_pos.mpr hm')
  have ht := (((((hk.sub_const (slope w θ)).abs.add
    (tolerance_ratio (w := w) (θ := θ) hn)).add (constant_ratio hn B)).div_const a).add
    (constant_ratio hn 1))
  simp only [sub_self,abs_zero,zero_add,zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall (fun i => by positivity)) ?_ ht
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < (n i:ℝ) := by exact_mod_cast hi
  have hv : 0 ≤ tolerance w θ (n i) := Real.sqrt_nonneg _
  let r := |(k i:ℝ)-n i*slope w θ| + tolerance w θ (n i) + B
  have hceil : (reserve w θ Q B (n i) (k i):ℝ) ≤ r/a+1 :=
    (Nat.ceil_lt_add_one (show 0 ≤ r/a by unfold r; positivity)).le
  apply le_trans (div_le_div_of_nonneg_right hceil hp.le)
  rw [show (k i:ℝ)/n i - slope w θ = ((k i:ℝ) - n i*slope w θ)/n i by field_simp,
    abs_div,abs_of_pos hp]
  unfold r
  exact le_of_eq (by ring)

variable [Nonempty α]

/-- A complete limit at each interior tilted mean. Positivity is made
explicit to exclude spurious conclusions from the convention log 0 = 0. -/
theorem coefficient_limit (hw : CanFill w Q B) (hm : 0 < slope w θ) (hm' : slope w θ < Q)
    (hn : Tendsto n l atTop) (hk : Tendsto (fun i => (k i:ℝ) / n i) l (𝓝 (slope w θ))) :
    (∀ᶠ i in l, 0 < ((inventory w)^(n i)).coeff (k i)) ∧
    Tendsto (fun i => Real.log (((inventory w)^(n i)).coeff (k i)) / n i)
      l (𝓝 (entropy w θ)) := by
  have hr := reserve_ratio (B := B) hm hm' hn hk
  have hall : ∀ᶠ i in l, 0 < (n i:ℝ) ∧ reserve w θ Q B (n i) (k i) ≤ n i := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0),
      hr.eventually_lt tendsto_const_nhds zero_lt_one] with i hi h
    have hp : 0 < (n i:ℝ) := by exact_mod_cast hi
    exact ⟨hp,by exact_mod_cast ((div_lt_one hp).mp h).le⟩
  have hh := (hk.mul_const θ).const_sub (pressure w θ)
  have hl := (hh.sub (hr.mul_const (loss w θ Q))).sub (constant_ratio hn (Real.log 2))
  rw [zero_mul,sub_zero,sub_zero] at hl
  constructor
  · filter_upwards [hall] with i hi
    exact (coefficient_estimate θ hw hm hm' hi.2).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hh ?_ ?_
  · filter_upwards [hall] with i hi
    have hd := (coefficient_estimate θ hw hm hm' hi.2).2.1
    refine le_trans ?_ (div_le_div_of_nonneg_right hd hi.1.le)
    exact le_of_eq (by have hp := hi.1; field_simp)
  · filter_upwards [hall] with i hi
    have hd := (coefficient_estimate θ hw hm hm' hi.2).2.2
    refine le_trans (div_le_div_of_nonneg_right hd hi.1.le) ?_
    exact le_of_eq (by have hp := hi.1; field_simp)

end Jammed.Population.Entropy
