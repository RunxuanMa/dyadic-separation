import Overshoot

/-! A scalar bound for the discrepancy away from the two endpoint layers. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {E M : ℝ} {v : ℤ → ℝ}

lemma clipped_penalty (hj : 3 ≤ j) (p : Params j) {x y Z : ℝ}
    (hm : 0 ≤ M) (hs : |x|+|y| ≤ 3)
    (hz : 0 ≤ Z) (he : M < |x|+|y| → -Z ≤ penalty p (y-x)) :
    factor p*(clip M y-clip M x) - penalty p (y-x) ≤ 24*M^2 + Z := by
  let t := clip M y-clip M x
  let z := y-x
  have ha := p.amp
  have ht := theta_range hj p
  have hθ : 0 ≤ theta p := by linarith
  have hb : |t| ≤ 2*M := (abs_sub _ _).trans (by linarith [clip_le hm x,clip_le hm y])
  have hc : theta p*t^2 ≤ 24*M^2 := by
    have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2*M)).mpr hb
    rw [sq_abs] at h₂
    linarith [mul_le_mul (by linarith : theta p ≤ 6) h₂ (sq_nonneg _) (by norm_num)]
  change factor p*t - penalty p z ≤ _
  by_cases hl : |x|+|y| ≤ M
  · have h : t = z := by
      unfold t z
      rw [clip_same (by linarith [abs_nonneg x] : |y| ≤ M),
        clip_same (by linarith [abs_nonneg y] : |x| ≤ M)]
    rw [← h]; unfold factor penalty; linarith
  by_cases hu : 0 ≤ z
  · have h₁ : t ≤ z := clip_diff M hu le_rfl
    have h₂ : z ≤ 3 := by unfold z; linarith [neg_le_abs x,le_abs_self y]
    have h₃ := mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0 ≤ p.A-t-z)
    unfold factor penalty
    linarith [mul_nonneg hθ h₃]
  have hn : t ≤ 0 := sub_nonpos.mpr (clip_mono M (by unfold z at hu; linarith))
  have h₄ : -Z ≤ penalty p z := he (lt_of_not_ge hl)
  linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith [factor_range hj p] : 0 ≤ factor p) hn,
    sq_nonneg M]

lemma Scale.gap_mid (h : Scale p B f b s D) (hm : D ≤ M) {i : ℤ}
    (hs : |remMass p f b s i|+|remMass p f b s (i+Y j)| ≤ 3)
    (hc : M < |remMass p f b s i|+|remMass p f b s (i+Y j)| → D ≤ E)
    (hn : 0 ≤ E) (hq : s.q i ≠ s.q (i+Y j)) :
    linearLoss p s (truncRem p f b s M) i - losses p f i ≤
      24*M^2 + 1200*(E+spike p f D i) := by
  have hj := h.chall.size
  have hz : 0 ≤ 1200*(E+spike p f D i) := by linarith [spike_nn p f D i]
  have hh := h.spike_floor i
  rw [linear_piece,inc,truncRem,truncRem]
  have hw := remMass_window p f b s i
  rcases h.spaced.jump_count i with he|he|he
  · exact False.elim (hq he.symm)
  · rw [if_pos he.le]
    rw [he,Int.cast_add,Int.cast_one] at hw
    have hl : losses p f i = penalty p (remMass p f b s (i+Y j)-remMass p f b s i) := by
      rw [losses,show win p f i=remMass p f b s (i+Y j)-remMass p f b s i by linarith]
    rw [hl]
    exact clipped_penalty hj p (h.nn.trans hm) hs hz (fun ht => by linarith [hc ht])
  rw [if_neg (by omega : ¬ s.q (i+Y j) ≤ s.q i+1),← mul_neg,neg_sub]
  rw [he,Int.cast_add,Int.cast_ofNat] at hw
  have hl : losses p f i = penalty p (remMass p f b s i-remMass p f b s (i+Y j)) := by
    rw [losses,show win p f i=p.A-(remMass p f b s i-remMass p f b s (i+Y j)) by linarith]
    unfold penalty; ring
  rw [hl]; rw [add_comm] at hs hc
  exact clipped_penalty hj p (h.nn.trans hm) hs hz (fun ht => by linarith [hc ht])

end Separation.Square.InfiniteJumps.Grid
