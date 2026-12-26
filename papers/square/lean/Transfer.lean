import HighLoss

/-! The loss comparison implies the two interval bounds used in the feedback argument. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {E M : ℝ} {v : ℤ → ℝ}

lemma linear_point {x y : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1) :
    x-ε*|x|-2*deficit (y-x) ≤ y-ε*|y| := by
  have h : |y|-|x| ≤ |y-x| := (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub y x)
  have ha := mul_le_mul_of_nonneg_left h he
  have hb := mul_le_mul_of_nonneg_right he' (abs_nonneg (y-x))
  linarith [abs_deficit (y-x)]

lemma Scale.linear_segment (h : Scale p B f b s D) (hv : Limited j v M)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : 200*B ≤ ε*P j)
    (a : ℤ) {l : ℤ} (ht : 0 < l) (hu : l ≤ P j) :
    segment a l (fun i => linearLoss p s v (Y j*i)) ≤
      (P j:ℝ)*segment a l (density p f)+ε*(120*M)*P j+2*phaseMass j (gapLoss p f s v) := by
  have hh (i : ℤ) : linearLoss p s v (Y j*i) ≤ (P j:ℝ)*density p f i+ε*(120*M)+
      2*gapLoss p f s v (Y j*i) := by
    unfold gapLoss
    linarith [h.chall.fine_slope he he' hl i,
      linear_point (x := linearLoss p s v (Y j*i)) (y := losses p f (Y j*i)) he.le he',
      mul_le_mul_of_nonneg_left (hv.linear_cap h.chall.size p s (Y j*i)) he.le]
  have hz := gap_per p s h.chall.per hv.1
  have ha := segment_dom (phase_per hz) (fun _ => deficit_nn _) a hu
  rw [phaseMass,sum_conjugate hz] at ha
  apply (sum_le_sum (s := residues l) (fun i _ => hh (a+i))).trans
  rw [sum_add_distrib,sum_add_distrib,sum_const,← mul_sum,← mul_sum,nsmul_eq_mul,res_card ht]
  have hm := hv.nonneg
  unfold segment at ha ⊢
  dsimp only at ha
  linarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (l:ℝ) ≤ P j)
    (by positivity : 0 ≤ ε*(120*M))]

lemma Scale.transport (h : Scale p B f b s D) (hv : Limited j v M)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : 200*B ≤ ε*P j) (hs : SegmentMix j ε)
    (hn : phaseMass j (lowNeg s v (Y j)) ≤ E*P j)
    (hg : phaseMass j (gapLoss p f s v) ≤ E*P j)
    (hm : 14000*ε*M ≤ E) (a : ℤ) {l : ℤ} (ht : 0 < l) (hu : l ≤ P j) :
    98*l*phaseMass j (upLow s v) ≤ (P j:ℝ)^2*(segment a l (density p f)+200*E) := by
  have hp := real_period j
  have hM := hv.nonneg
  have hE : 0 ≤ E := (by positivity : 0 ≤ 14000*ε*M).trans hm
  have hl' : (0:ℝ) < l := by exact_mod_cast ht
  have hu' : (l:ℝ) ≤ P j := by exact_mod_cast hu
  have h₁ := (abs_le.mp (hs _ (linear_per p s hv.1) a l ht hu)).1
  rw [linear_total p s hv.1] at h₁
  have h₂ := mul_le_mul_of_nonneg_right (hv.linear_tv h.chall.size p s)
    (by positivity : 0 ≤ ε*(P j:ℝ)*P j)
  have h₃ := mul_le_mul_of_nonneg_left (h.linear_segment hv he he' hl a ht hu) hp.le
  have h₄ := mul_le_mul_of_nonneg_left hg hp.le
  have h₅ := mul_le_mul_of_nonneg_right hm (sq_nonneg (P j:ℝ))
  have hf := factor_range h.chall.size p
  have hu₁ : 0 ≤ phaseMass j (upLow s v) := sum_nonneg fun _ _ => upLow_nn _ _ _
  have hn₁ : 0 ≤ phaseMass j (lowNeg s v (Y j)) := sum_nonneg fun _ _ => deficit_nn _
  have ha := mul_le_mul_of_nonneg_right hf.1 (mul_nonneg hl'.le hu₁)
  have hb := mul_le_mul (mul_le_mul hu' hf.2 (by linarith : 0 ≤ factor p) hp.le) hn hn₁
    (by positivity)
  linarith [show 0 ≤ (P j:ℝ)^2*E by positivity,
    show 0 ≤ ε*M*(P j:ℝ)^2 by positivity]

lemma Scale.to_feedback (h : Scale p B f b s D) (hv : Limited j v M)
    (he : 0 < ε) (he' : ε ≤ 1) (hl : 200*B ≤ ε*P j) (hs : SegmentMix j ε)
    (hn : phaseMass j (lowNeg s v (Y j)) ≤ E*P j)
    (hg : phaseMass j (gapLoss p f s v) ≤ E*P j)
    (hm : 14000*ε*M ≤ E) : Feedback p f s v (200*E) := by
  have hp := real_period j
  have hM := hv.nonneg
  have hE : 0 ≤ E := (by positivity : 0 ≤ 14000*ε*M).trans hm
  have hL : 0 ≤ phaseMass j (upLow s v) := sum_nonneg fun _ _ => upLow_nn _ _ _
  refine ⟨by positivity,?_,?_⟩
  · intro i l ht hu
    have hh := h.transport hv he he' hl hs hn hg hm i ht hu
    have ht' : (0:ℝ) < l := by exact_mod_cast ht
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    linarith [show 0 ≤ 98*l*phaseMass j (upLow s v) by positivity]
  intro i
  have hh := h.transport hv he he' hl hs hn hg hm i h.spaced.over.2.2.1 h.spaced.over.2.2.2
  have ha : 9*(P j:ℝ) ≤ 98*overhang j := by
    exact_mod_cast (show 9*P j ≤ 98*overhang j by have := h.spaced.len; have := h.spaced.over; omega)
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_right ha hL]

end Separation.Square.InfiniteJumps.Grid
