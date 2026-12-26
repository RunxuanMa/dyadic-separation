import StrictScale

/-! Every strict challenger has a definite discrepancy from the clipped linearized penalty. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {E M : ℝ} {v : ℤ → ℝ}

def tiny : ℝ := 1/1000000000000000
lemma tiny_pos : 0 < tiny := by unfold tiny; norm_num

lemma Scale.no_small_error (h : Scale p B f b s D) (hd : 0 < D) (hm : D ≤ M)
    (hn : phaseMass j (lowNeg s (truncRem p f b s M) (Y j)) ≤ tiny*D*P j)
    (hg : phaseMass j (gapLoss p f s (truncRem p f b s M)) ≤ tiny*D*P j)
    (hr : Feedback p f s (truncRem p f b s M) (200*(tiny*D))) : False := by
  have hp := real_period j
  have hu : D ≤ D/2 := by
    apply h.least
    constructor
    · have ht := h.loss_control hm hr
      dsimp only at ht
      unfold tiny at ht hn hg
      linarith [mul_pos hd hp]
    intro i hi
    have ha := h.flat_core hm hr hi
    unfold tiny at ha
    linarith
  linarith

theorem gap_forced (B : ℝ) {K : ℝ} (hk : 1 ≤ K) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ),
    Scale p B f b s D →
    tiny*D*P j < phaseMass j (gapLoss p f s (truncRem p f b s (K*D))) := by
  have hK : 0 < K := by linarith
  let η := tiny/(14000*K)
  have hη : 0 < η := by unfold η; exact div_pos tiny_pos (by positivity)
  have hu : η ≤ 1 := by unfold η tiny; rw [div_le_iff₀ (by positivity)]; linarith
  have he : 14000*η*K = tiny := by unfold η; field_simp
  filter_upwards [positive_eventually,lowNeg_small hη,segment_mix hη,absorb_period (200*B) hη]
    with j hp hl hs ha
  intro p f b s D h
  have hd := hp p B f b s D h
  have hm : D ≤ K*D := le_mul_of_one_le_left hd.le hk
  have hn : phaseMass j (lowNeg s (truncRem p f b s (K*D)) (Y j)) ≤ tiny*D*P j := by
    apply (hl p B f b s D _ h hm).trans
    apply mul_le_mul_of_nonneg_right _ (real_period j).le
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_pos hη hK]) hd.le
  by_contra! hg
  have hh : 14000*η*(K*D) ≤ tiny*D := by rw [← mul_assoc,he]
  exact h.no_small_error hd hm hn hg (h.to_feedback (h.limited hm) hη hu ha hs hn hg hh)

end Separation.Square.InfiniteJumps.Grid
