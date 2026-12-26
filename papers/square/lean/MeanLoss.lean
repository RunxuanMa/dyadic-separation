import RowMean

/-! Weighted comparison bounds the mean of the oblique penalty from above. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Finset
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B ε D : ℝ}

lemma real_period (j : ℕ) : (0:ℝ) < P j := by exact_mod_cast p_pos j

lemma Challenger.cost_slant (h : Challenger p B f)
    (hr : ∀ i, aboveMin p i ≤ P j) (hd : expense p f ≤ D) :
    ∑ i ∈ residues (P j), aboveMin p i * losses p f (Y j*i) ≤
      (P j:ℝ)*(D+100000*B^3) := by
  have hb := h.posB
  have hn := real_period j
  have hh (i : ℤ) : aboveMin p i * losses p f (Y j*i) ≤
      (P j:ℝ)*(density p f i * aboveMin p i) + ((P j:ℝ)*(100*B))*|density p f i| := by
    linarith [mul_le_mul_of_nonneg_left (h.scaled_slant i) (aboveMin_nn p i),
      mul_le_mul_of_nonneg_right (hr i) (show 0 ≤ 100*B*|density p f i| by positivity)]
  apply (sum_le_sum (fun i _ => hh i)).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  unfold expense weightedCost at hd
  linarith [mul_le_mul_of_nonneg_left hd hn.le,
    mul_le_mul_of_nonneg_left h.d_total (show 0 ≤ (P j:ℝ)*(100*B) by positivity)]

theorem mean_loss_upper (hb : 100 ≤ B) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      expense p f ≤ D → phaseMass j (losses p f) ≤ ε*P j := by
  have hB : 0 < B := by linarith
  let T := 100000*B^3
  have ht : 0 < T := by unfold T; positivity
  let δ := ε/(2*T)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : T*δ = ε/2 := by unfold δ; field_simp
  filter_upwards [weighted_mix hd,aboveMin_small (show (0:ℝ) < 1 by norm_num),
    depth_grows 1,depth_grows (2*(D+T)/ε)] with j hw hr h1 h2
  intro p f h hc
  have hp := real_period j
  have hdep : 0 < depth p := by linarith [h1 p]
  have hs := (abs_le.mp (hw p _ (h.per.losses p))).1
  rw [show phaseMass j (aboveMin p) = (P j:ℝ)*depth p from depth_total h.size p] at hs
  have hl : ∑ i ∈ residues (P j), aboveMin p i * losses p f (Y j*i) ≤
      (P j:ℝ)*(D+T) := h.cost_slant (fun i => by simpa using hr p i) hc
  have hv : phaseTV j (losses p f) ≤ T := h.g_variation
  have ha := (div_le_iff₀ he).mp (h2 p)
  have hu := mul_le_mul_of_nonneg_right hv (show 0 ≤ δ*(P j:ℝ)*((P j:ℝ)*depth p) by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (P j:ℝ)*depth p by positivity)
  linarith [mul_le_mul_of_nonneg_left hl hp.le, mul_le_mul_of_nonneg_left ha
    (sq_nonneg (P j:ℝ)),congrArg (fun c => c*(P j:ℝ)^2*depth p) heq]

end Separation.Square.InfiniteJumps.Grid
