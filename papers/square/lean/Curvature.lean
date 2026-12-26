import LabelBound
import ScoreReduction

/-! Unconditional curvature estimate on the norm −39 orbit. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Jump

variable {j : ℕ}

lemma cornerBudget (hj : Large j) :
    16 * cornerError j ≤ (population j:ℝ)/10^8 := by
  obtain ⟨hw,hv⟩ := hj.real
  have h₁ := mul_le_mul_of_nonneg_right hw (show 0 ≤ (V j:ℝ)+1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_right hv (show 0 ≤ (W j:ℝ)+1 by linarith)
  unfold cornerError
  linarith [population_area j]

theorem frame_bound (hj : Large j) {b : ℝ} (hb : |b| ≤ 1) (hu : b ≤ 58/100)
    {m d : ℤ} (hm : Safe j m 40) (hd : Label (P j) (X j) m d) :
    frame j b (m+X j) + frame j b (m-X j) - 2*frame j b m ≤
    (22018/10000-(d:ℝ))*cornerScale j b := by
  have hn : 0 ≤ (population j:ℝ) := Nat.cast_nonneg _
  have hs := cornerScale_lower hj.1 hu
  have hp := mul_le_mul_of_nonneg_right (pulse_le hj.1 hd)
    (show 0 ≤ cornerScale j b by linarith)
  obtain ⟨hw,hv,-⟩ := geom_bounds hj.1
  have h₁ := mass_bounds (show 100 ≤ W j by omega) (show 0 < V j by omega)
  rw [← population_area] at h₁
  have h₂ := mul_nonneg (show 0 ≤ mass (W j) (V j) by linarith) (rate_range hj.1).1.le
  have h₃ := (abs_le.mp (corner_estimate hj.1 hb m)).2
  rw [corner_exact hj.1 hm] at h₃
  have h₄ := (abs_le.mp (remainder_bound hj hb hm)).2
  rw [frame_second]
  linarith [cornerBudget hj]

lemma coeff_side (hj : 3 ≤ j) (p : Params j) :
    coeff p * side j = 39/4 * p.A := by
  have hs := side_pos hj
  have hk := k_pos hj
  unfold coeff radius
  rw [show (V j:ℝ) = k j by simp [V]]
  field_simp; ring

lemma coeff_bounds (hj : 3 ≤ j) (p : Params j) :
    0 < coeff p ∧ 40 ≤ coeff p * population j := by
  have he := coeff_side hj p
  have ha := p.amp.1
  have hc : 0 < coeff p := pos_of_mul_pos_left (by linarith : 0 < coeff p * side j)
    (side_pos hj).le
  refine ⟨hc,?_⟩
  have hu : side j ≤ 2 * population j := by
    unfold side; linarith [population_area j,(sizes hj).1,(sizes hj).2.1]
  linarith [mul_le_mul_of_nonneg_left hu hc.le]

/-- The curvature hypothesis for the first variations is unconditional. -/
theorem firstCurvature (hj : Large j) (p : Params j) : FirstCurvature p := by
  obtain ⟨h₁,h₂⟩ := tilt_bounds p.tilt
  obtain ⟨hl,hr⟩ := slope_range hj.1 h₁ h₂
  have hb : |slope j p.t| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hu : slope j p.t ≤ 58/100 := by linarith
  obtain ⟨hc,hn⟩ := coeff_bounds hj.1 p
  refine ⟨coeff p * cornerScale j (slope j p.t),?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left (cornerScale_lower hj.1 hu) hc.le]
  intro m hm d hd
  rw [firstWeight_frame hj.1,firstWeight_frame hj.1,firstWeight_frame hj.1]
  linarith [mul_le_mul_of_nonneg_left (frame_bound hj hb hu hm hd) hc.le]

/-- One-sided second difference of the exact, nonlinear distance sums. -/
theorem weightBound : ∀ᶠ j in atTop, ∀ p : Params j, WeightBound p := by
  filter_upwards [large_eventually,weight_transfer] with j hj ht
  exact fun p => ht p (firstCurvature hj p)

/-- Only the upper estimate for arbitrary right-hand competitors remains. -/
theorem infinite_of_pairs
    (h : ∀ᶠ j in atTop, ∃ p : Params j,
      ∀ y, Above (spacing j p.u) y → PairBound p y) :
    {n : ℕ | 0 < J n}.Infinite := by
  apply infinite_of_estimates
  filter_upwards [h,weightBound] with j he hw
  obtain ⟨p,hp⟩ := he
  exact ⟨p,hw p,hp⟩

end Separation.Square.InfiniteJumps.Grid
