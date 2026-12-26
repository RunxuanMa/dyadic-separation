import GapError

/-! The excess of the negative short windows above six times the scale has definite mass. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

def clipFactor : ℝ := 10^26
def scaleLimit : ℝ := 1/10^100
def fraction : ℝ := 1/10^20

lemma scaleLimit_pos : 0 < scaleLimit := by unfold scaleLimit; positivity
lemma fraction_pos : 0 < fraction := by unfold fraction; positivity

namespace Scale
variable {K : ℝ} (h : Scale p B f b s D)
include h

lemma charge_per (K : ℝ) : Cyclic (P j) (charge p f b s D K) := by
  intro i l hi
  unfold charge toll
  rw [h.tail_per _ _ hi,band_per s 4 _ _ hi,h.per _ _ hi]

lemma charge_mass (hk : 1 ≤ K) :
    phaseMass j (charge p f b s D K) ≤
      3000*D*P j/K + D*32 + K*D*(3000*D*P j+160) := by
  unfold phaseMass charge toll
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_div]
  have hc := band_sum s 4
  unfold phaseMass at hc
  rw [hc,Int.cast_ofNat,show (8:ℝ)*4=32 by norm_num]
  exact add_le_add (add_le_add (div_le_div_of_nonneg_right h.tail_sum (by linarith)) le_rfl)
    (mul_le_mul_of_nonneg_left h.total_rem (mul_nonneg (by linarith) h.nn))

lemma gap_mass (hk : 1 ≤ K) (hm : K*D ≤ 1) :
    phaseMass j (gapLoss p f s (truncRem p f b s (K*D))) ≤
    24*(K*D)^2*P j + 4000*(3000*D*P j/K + D*32 + K*D*(3000*D*P j+160)) +
      2000*phaseMass j (spike p f D) := by
  apply (sum_le_sum (s := residues (P j)) (fun i _ => h.gap_bound hk hm i)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,res_card (p_pos j),← mul_sum,sum_add_distrib,
    sum_add_distrib,sum_shift (p_pos j) (h.charge_per K)]
  have ht := h.charge_mass hk
  unfold phaseMass at ht ⊢
  linarith

lemma spike_large (hd : D ≤ scaleLimit) (hp : (10:ℝ)^60 ≤ P j)
    (hg : tiny*D*P j < phaseMass j (gapLoss p f s (truncRem p f b s (clipFactor*D)))) :
    fraction*D*P j < phaseMass j (spike p f D) := by
  have hn := h.nn
  unfold scaleLimit at hd
  have hm := h.gap_mass (K := clipFactor) (by unfold clipFactor; norm_num)
    (by unfold clipFactor; linarith)
  unfold clipFactor tiny fraction at *
  have ha := mul_le_mul_of_nonneg_left hd (mul_nonneg hn (real_period j).le)
  have hb := mul_le_mul_of_nonneg_left hp hn
  linarith only [hg,hm,ha,hb,hn]

end Scale

theorem spike_large_eventually (B : ℝ) : ∀ᶠ j in atTop, ∀ (p : Params j)
    (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ), Scale p B f b s D → D ≤ scaleLimit →
    fraction*D*P j < phaseMass j (spike p f D) := by
  filter_upwards [gap_forced B (K := clipFactor) (by unfold clipFactor; norm_num),
    grid_grows (10^60)] with j hg hp
  intro p f b s D h hd
  exact h.spike_large hd hp.2.2 (hg p f b s D h)

end Separation.Square.InfiniteJumps.Grid
