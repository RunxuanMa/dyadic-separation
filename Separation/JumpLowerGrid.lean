import Separation.JumpSymmetric
import Separation.JumpMix
import Separation.JumpNormalize

/-! # A quadratic bound for the lower midpoint difference on the grid

The coupled transfers use mass `s²-(s-w)²`. On the right, the remaining
difference to `(s+w)²` is handled by monotonicity of the unnormalized energy.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpWeights

private lemma mix_mass {m : ℕ} {w a η : ℝ} {q : Cell m → ℝ}
    (hm : 0 < m) (hw : 0 < w) (hη : 0 < η) (ha : η ≤ a) (ha' : a ≤ 1-η)
    (hm' : 1/(m:ℝ) ≤ w) (hk : w ≤ η^2/4) (hq : q ∈ feasible (prob (Cell m)) a) :
    ∃ e : Equiv.Perm (Cell m), (∀ i, ‖grid m (e i)-grid m i‖ ≤ 4*(4/η^2+1)*w) ∧
      2*w ≤ ∑ i, min (q i) (prob (Cell m) (e i)-q (e i)) := by
  let k := ⌈4*w*m/η^2⌉₊
  have hm₀ : 0 < (m:ℝ) := by positivity
  have hk₀ : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hkm : k ≤ m := by
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ (by positivity : 0 < η^2)]
    linarith only [mul_le_mul_of_nonneg_right hk hm₀.le]
  obtain ⟨e,he,hq'⟩ := grid_mix hm hk₀ hkm hη ha ha' hq
  refine ⟨e,fun i => (he i).trans ?_,le_trans ?_ hq'⟩
  · have hk' : (k:ℝ) < 4*w*m/η^2+1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ hm₀]
    rw [show 4*w*m/η^2 = 4/η^2*w*m by ring] at hk'
    linarith only [hk',(div_le_iff₀ hm₀).mp hm']
  have hk' : 4*w*m/η^2 ≤ (k:ℝ) := Nat.le_ceil _
  rw [le_div_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ (by positivity : 0 < η^2)).mp hk']

theorem grid_lower {n : ℕ} {s w η : ℝ} (hn : 0 < n) (hw : 0 < w)
    (hl : 1/2 ≤ s-w) (hr : s+w ≤ 1) (hη : 0 < η) (ha : η ≤ s^2)
    (ha' : s^2 ≤ 1-η) (hm : 1/(8*(n:ℝ)) ≤ w) (hk : w ≤ η^2/4) :
    2*(benchmark n (s^2)/s^4) ≤ benchmark n ((s-w)^2)/(s-w)^4 +
      benchmark n ((s+w)^2)/(s+w)^4 + (16*(16*(4/η^2+1))+1000000)*w^2 := by
  have hs : 0 < s := by linarith
  have hs' : s^2 ≤ 1 := by linarith
  have h8 : 0 < 8*n := by omega
  let h := s^2-(s-w)^2
  have hh : 0 < h := sub_pos.mpr (pow_lt_pow_left₀ (by linarith : s-w < s)
    (by linarith) (by norm_num))
  have hh' : h ≤ 2*w := by unfold h; nlinarith
  have hs₂ : s^2+h ≤ (s+w)^2 := by unfold h; nlinarith
  obtain ⟨q,hq,heq,_⟩ := exists_optimizer (grid (8*n)) (prob_nonneg _) (sum_prob h8)
    ⟨sq_nonneg s,hs'⟩
  obtain ⟨e,hd,he⟩ := mix_mass h8 hw hη ha ha' (by simpa using hm) hk hq
  have hpair := paired_energy (X := grid (8*n)) hq hs' hh e hd (hh'.trans he)
  rw [heq,show s^2-h = (s-w)^2 by unfold h;ring] at hpair
  have hmono := optimum_mono (grid (8*n)) (prob_nonneg _) (sum_prob h8)
    (by positivity) hs₂ (pow_le_one₀ (by positivity) hr)
  refine normalize_lower hn hw hl hr (hpair.trans (add_le_add (add_le_add le_rfl hmono) ?_))
    (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh'
    (show 0 ≤ 4*(4/η^2+1)*w by positivity)]

end Separation.Square.Jump
