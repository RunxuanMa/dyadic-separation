import WindowLower

/-! Contraction of the negative part of the slant penalty. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {B ε : ℝ}

def rebound (p : Params j) (f : ℤ → ℝ) :=
  theta p * (175/1000 * deficit (meanLoss p f))

def lossFall (p : Params j) (f : ℤ → ℝ) (i : ℤ) := deficit (losses p f i)

lemma rebound_bounds (hj : 3 ≤ j) (p : Params j) (f : ℤ → ℝ) :
    0 ≤ rebound p f ∧ rebound p f ≤ 987/1000 * deficit (meanLoss p f) := by
  have ht := theta_range hj p
  unfold rebound
  constructor
  · exact mul_nonneg (by linarith) (mul_nonneg (by norm_num) (deficit_nn _))
  linarith [mul_le_mul_of_nonneg_right ht.2 (deficit_nn (meanLoss p f))]

lemma Challenger.lossFall_le (h : Challenger p B f) (hs : SegmentFloor p f ε)
    (he : 0 < ε) (i : ℤ) :
    lossFall p f i ≤ rebound p f * win p f i +
      200*B^2*((ε+shortFall p f (i+Y j)+shortFall p f (i+2*Y j))+shortFall p f i) := by
  let u := ε+shortFall p f (i+Y j)+shortFall p f (i+2*Y j)
  have hu : 0 ≤ u := by
    unfold u shortFall
    linarith [deficit_nn (win p f (i+Y j)),deficit_nn (win p f (i+2*Y j))]
  have hw := h.window_ceiling hs i
  have ht := theta_range h.size p
  have hr := rebound_bounds h.size p f
  have hv := abs_le.mp (h.w_bound i)
  have hb := h.large
  have hx : theta p * win p f i ≤ 200*B^2 := by nlinarith
  have hn : 0 ≤ 200*B^2 := by positivity
  change deficit (theta p * win p f i * (p.A-win p f i)) ≤
    rebound p f * win p f i + 200*B^2*(u+deficit (win p f i))
  rcases le_total 0 (win p f i) with hi|hi
  · have ht' := mul_nonneg (by linarith : 0 ≤ theta p) hi
    rw [deficit,max_le_iff]
    constructor
    · have ha : win p f i - p.A ≤ 175/1000 * deficit (meanLoss p f)+u := by unfold u; linarith
      unfold rebound
      linarith [mul_le_mul_of_nonneg_left ha ht',mul_le_mul_of_nonneg_right hx hu,
        mul_nonneg hn (deficit_nn (win p f i))]
    exact add_nonneg (mul_nonneg hr.1 hi) (mul_nonneg hn (add_nonneg hu (deficit_nn _)))
  have ha : rebound p f ≤ 100*B^2 := by
    linarith [(deficit_le _).trans h.mean_bound,deficit_nn (meanLoss p f)]
  have hz : theta p * (p.A-win p f i) + rebound p f ≤ 200*B^2 := by
    nlinarith [p.amp]
  rw [deficit,max_le_iff,deficit,max_eq_left (by linarith : 0 ≤ -win p f i)]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hz (neg_nonneg.mpr hi),mul_nonneg hn hu]
  linarith [mul_le_mul_of_nonneg_right ha (neg_nonneg.mpr hi),mul_nonneg hn hu,
    mul_nonneg hn (neg_nonneg.mpr hi)]

lemma window_mass (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) :
    phaseMass j (win p f) ≤ 1002/1000 * P j := by
  have h : -(1002/1000) ≤ low j p.A (Y j) := by
    have hl := (low_range hj p.amp.1 p.amp.2).1
    rw [← diag_step] at hl
    unfold low at *
    rw [Int.cast_add,Int.cast_one] at hl
    have hd := (drift_range hj p.amp.1 p.amp.2).2
    unfold drift at hd
    linarith
  simp only [phaseMass,win,inc,sum_sub_distrib,sum_shift (p_pos j) hf,sum_const,
    nsmul_eq_mul,res_card (p_pos j)]
  linarith [mul_le_mul_of_nonneg_left h (real_period j).le]

lemma rebound_total (hj : 3 ≤ j) (p : Params j) (hf : Cyclic (P j) f) :
    rebound p f * phaseMass j (win p f) ≤ 99/100 * phaseMass j (lossFall p f) := by
  have hp := real_period j
  have hu : (P j:ℝ)*deficit (meanLoss p f) ≤ phaseMass j (lossFall p f) := by
    rw [deficit,mul_max_of_nonneg _ _ hp.le,mul_zero,mul_neg,scale_mean hj,phaseMass,← sum_neg_distrib]
    exact max_le (sum_le_sum (fun _ _ => minus_deficit _)) (sum_nonneg fun _ _ => deficit_nn _)
  obtain ⟨hl,hr⟩ := rebound_bounds hj p f
  apply (mul_le_mul_of_nonneg_left (window_mass hj p hf) hl).trans
  linarith [mul_le_mul_of_nonneg_left hr hp.le,mul_nonneg hp.le (deficit_nn (meanLoss p f))]

lemma Challenger.loss_contraction (h : Challenger p B f) (hs : SegmentFloor p f ε)
    (he : 0 < ε) (hh : phaseMass j (shortFall p f) ≤ ε*P j) :
    phaseMass j (lossFall p f) ≤ 80000*B^2*ε*P j := by
  have ha := sum_le_sum (s := residues (P j)) (fun i _ => h.lossFall_le hs he i)
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,res_card (p_pos j),
    sum_shift (p_pos j) (h.per.shortFall p)] at ha
  have hu := rebound_total h.size p h.per
  unfold phaseMass at hu hh ⊢
  linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg B)]

theorem loss_fall_small (hb : 100 ≤ B) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (f : ℤ → ℝ), Challenger p B f →
      phaseMass j (lossFall p f) ≤ ε*P j := by
  have hB : 0 < B := by linarith
  let δ := ε/(80000*B^2)
  have hd : 0 < δ := by unfold δ; positivity
  have heq : 80000*B^2*δ = ε := by unfold δ; field_simp
  filter_upwards [segment_floor hb hd,short_fall_small hb hd] with j h hs
  intro p f hc
  exact (hc.loss_contraction (h p f hc) hd (hs p f hc)).trans (by rw [heq])

end Separation.Square.InfiniteJumps.Grid
