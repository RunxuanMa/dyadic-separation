import FiveSample

/-! A nonnegative majorant for the penalty at sampled positions. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

def sampleCost (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ) (i : ℤ) :=
  let v := truncRem p f b s D
  lossFall p f i + 2*(P j:ℝ)*|v (Y j*i+1)-v (Y j*i)|

namespace Scale
variable (h : Scale p B f b s D)
include h

lemma sample_per : Cyclic (P j) (sampleCost p f b s D) := by
  intro i l hi
  have hh : P j ∣ Y j*i - Y j*l := by rw [← mul_sub]; exact dvd_mul_of_dvd_right hi _
  dsimp only [sampleCost]
  rw [lossFall_per p h.chall.per _ _ hi,h.trunc_per D _ _ hh,
    h.trunc_per D (Y j*i+1) (Y j*l+1) (by rwa [add_sub_add_right_eq_sub])]

lemma sample_total : phaseMass j (sampleCost p f b s D) ≤ 41*D*P j := by
  have hp := real_period j
  have hv := h.trunc_variation (le_refl D)
  unfold phaseMass sampleCost
  rw [sum_add_distrib,← mul_sum,sum_conjugate ((h.trunc_per D).diff 1).absolute]
  have hh := h.control.1
  unfold phaseTV at hv
  unfold phaseMass at hh ⊢
  dsimp only
  linarith [mul_le_mul_of_nonneg_left hv hp.le]

lemma sample_bounds (hi : Interior s (tick j) (Y j*i)) (hl : Interior s (tick j) (Y j*i+1))
    (he : s.q (Y j*i+1) = s.q (Y j*i)) :
    |losses p f i| ≤ sampleCost p f b s D i := by
  have ht := h.chall.scaled_slant (Y j*i)
  have hd : P j ∣ Y j*(Y j*i)-i := by
    refine ⟨2*(L j:ℤ)*H j*i,?_⟩
    linarith [congrArg (fun z => z*i) (involution j)]
  rw [h.chall.per.losses p _ _ hd] at ht
  have hh := remMass_step p f b s (Y j*i)
  rw [he,sub_self,zero_mul,add_zero] at hh
  unfold sampleCost
  dsimp only
  rw [h.exact_core le_rfl hi,h.exact_core le_rfl hl,← hh,abs_le,lossFall]
  have hp := real_period j
  have hb := h.chall.posB
  constructor
  · linarith [minus_deficit (losses p f i),mul_nonneg hp.le (abs_nonneg (density p f (Y j*i)))]
  linarith [deficit_nn (losses p f i),
    mul_le_mul_of_nonneg_left (le_abs_self (density p f (Y j*i))) hp.le,
    mul_le_mul_of_nonneg_right h.big (abs_nonneg (density p f (Y j*i))),
    mul_nonneg hb.le (abs_nonneg (density p f (Y j*i)))]

lemma sample_step (hi : Interior s (2*tick j) (Y j*i)) (hl : 0 ≤ l) (hu : l ≤ 3) :
    |losses p f (i+l*Y j)| ≤ sampleCost p f b s D (i+l*Y j) := by
  have hd : Y j*(i+l*Y j) = Y j*i+l+P j*(2*(L j:ℤ)*H j*l) := by
    linarith [congrArg (fun z => z*l) (involution j)]
  have ha := h.spaced.both hi hl (by omega)
  have hb := h.spaced.both hi (l := l+1) (by omega) (by omega)
  apply h.sample_bounds
  · rw [hd,interior_period]; exact ha.1
  · rw [hd,add_right_comm,interior_period,add_assoc]; exact hb.1
  rw [hd,add_right_comm (Y j*i+l),s.period,s.period,add_assoc (Y j*i) l 1,ha.2,hb.2]

end Scale

lemma sample_nn (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ) (i : ℤ) :
    0 ≤ sampleCost p f b s D i := by
  have hp := real_period j
  exact add_nonneg (deficit_nn _) (mul_nonneg (by positivity) (abs_nonneg _))

end Separation.Square.InfiniteJumps.Grid
