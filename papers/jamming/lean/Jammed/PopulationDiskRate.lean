import Jammed.PopulationRatios
import Jammed.PopulationContinuity

/-! # The entropy per disk of the checkerboard construction

For a prescribed density, the logarithmic growth of the word count
and that of the word count divided by eight have the same limit.
-/

noncomputable section
namespace Jammed.Population.Entropy
open Filter Topology Board

def diskRate (x : ℝ) := (Real.log 2+3*slotRate x) / divisor x

def lowerCount (j k : ℕ) : ℝ := (2:ℝ)^F j * (poly^H j).coeff k / 8

theorem continuous_diskRate : ContinuousOn diskRate (Set.Icc (0:ℝ) 7) := by
  have hd : Continuous divisor := continuous_const.add (continuous_const.mul continuous_id)
  exact (continuousOn_const.add (continuousOn_const.mul continuous_slot)).div hd.continuousOn
    (fun _ h => (divisor_pos h.1).ne')

theorem positive_diskRate {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 7) : 0 < diskRate x := by
  have hd := divisor_pos hx.1
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₀ := hx.1
  have hs : 0 ≤ slotRate x := le_trans (by positivity) (slot_bounds hx 0).1
  unfold diskRate
  positivity

theorem count_positive {j k : ℕ} (hc : 0 < (poly^H j).coeff k) :
    0 < lowerCount j k := by unfold lowerCount; positivity

private theorem count_log {j k : ℕ} (hc : 0 < (poly^H j).coeff k) :
    Real.log (lowerCount j k) =
      F j * Real.log 2 + Real.log ((poly^H j).coeff k) - Real.log 8 := by
  rw [lowerCount,Real.log_div (by positivity) (by norm_num),
    Real.log_mul (by positivity) (by positivity),Real.log_pow]

variable {x L : ℝ} {m k : ℕ → ℕ}

theorem log_count_limit (hL : 0 < L) (hx : x ∈ Set.Icc (0:ℝ) 7)
    (ht : Tendsto (fun n => density L n (m n)) atTop (𝓝 (target L x)))
    (hm : ∀ᶠ n in atTop, 3 ≤ m n ∧ base (m n) + k n = n)
    (hp : ∀ᶠ n in atTop, k n ≤ 7*H (m n) ∧ 0 < (poly^H (m n)).coeff (k n)) :
    Tendsto (fun n => Real.log (lowerCount (m n) (k n)) / n) atTop (𝓝 (diskRate x)) := by
  obtain ⟨hf,hh⟩ := site_ratios hL hx.1 ht (hm.mono fun _ he => he.1)
  obtain ⟨hn,hk⟩ := weight_ratios hL hx.1 ht hm
  have he := slot_limit hx hn hk hp
  have hl := ((hf.mul_const (Real.log 2)).add (hh.mul he)).sub
    (tendsto_const_nhds.div_atTop (a := Real.log 8) tendsto_natCast_atTop_atTop)
  rw [show 1/divisor x*Real.log 2 + 3/divisor x*slotRate x - 0 = diskRate x by
    unfold diskRate; ring] at hl
  apply hl.congr'
  filter_upwards [hp,hn.eventually (eventually_gt_atTop 0),eventually_gt_atTop (0:ℕ)]
    with n h hh' hn'
  rw [count_log h.2]
  field_simp

end Jammed.Population.Entropy
