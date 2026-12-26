import Fiber

/-! Global bounds on the unit increment and horizontal curvature, including the walls. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

variable {j : ℕ} {b : ℝ}

lemma Params.bRange (p : Params j) (hj : 3 ≤ j) :
    1/2 ≤ slope j p.t ∧ slope j p.t ≤ 58/100 ∧ |slope j p.t| ≤ 1 := by
  obtain ⟨hl,hr⟩ := tilt_bounds p.tilt
  obtain ⟨h₁,h₂⟩ := slope_range hj hl hr
  rw [abs_le]; exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma coeffUpper (hj : 3 ≤ j) (p : Params j) : coeff p * population j ≤ 200 := by
  obtain ⟨hw,hv,_⟩ := sizes hj
  have hu : (population j:ℝ) ≤ 2*side j := by
    unfold side
    nlinarith [population_area j]
  linarith [coeff_side hj p,p.amp.2,mul_le_mul_of_nonneg_left hu (coeff_bounds hj p).1.le]

lemma flux_bound (j : ℕ) (hb : |b| ≤ 1) (x y : ℤ) :
    |flux j b x y| ≤ 4*population j := by
  rw [show 4*(population j:ℝ) = ((W j:ℝ)+1)*(((V j:ℝ)+1)*2) by
    linarith [population_area j]]
  exact line_bound (by unfold W; omega) _ _ fun _ _ =>
    line_bound (by unfold V; omega) _ _ fun _ _ => gated_abs j hb _ _

lemma cost_step_bound (hj : 3 ≤ j) (p : Params j) (m : ℤ) :
    |cost p m - cost p (m-1)| ≤ 3200 := by
  have hp := (coeff_bounds hj p).1
  have hb := (p.bRange hj).2.2
  rw [cost_step hj,abs_mul,abs_of_pos hp]
  have hs : ((fiber j m).card:ℝ) ≤ 4 := by exact_mod_cast fiber_small j m
  apply (mul_le_mul_of_nonneg_left
    (sum_abs_bound _ _ _ (fun _ _ => flux_bound j hb _ _)) hp.le).trans
  linarith [mul_le_mul_of_nonneg_right hs
    (mul_nonneg hp.le (Nat.cast_nonneg (α := ℝ) (population j))),coeffUpper hj p]

theorem cost_dist (hj : 3 ≤ j) (p : Params j) (m u : ℤ) :
    |cost p (m+u) - cost p m| ≤ |(u:ℝ)| * 3200 := by
  simpa only [mul_one] using iterate_shift (cost p) 1 3200
    (fun t => by simpa using cost_step_bound hj p (t+1)) m u

lemma lineDelta_bound {w : ℤ} (hw : 0 ≤ w) (f : ℤ → ℤ → ℝ) (c : ℝ)
    (h : ∀ i a, |f i a| ≤ c) : |deltaLine w f| ≤ 8*(((w:ℝ)+1)*c) := by
  have hl : |tgt w f| ≤ 4*(((w:ℝ)+1)*c) :=
    border_bound _ _ _ (fun _ _ => line_bound hw _ _ (fun _ _ => h _ _))
  have hr : |src w f| ≤ 4*(((w:ℝ)+1)*c) :=
    border_bound _ _ _ (fun _ _ => line_bound hw _ _ (fun _ _ => h _ _))
  rw [delta_split hw]
  exact (abs_add_le _ _).trans (by linarith)

lemma mixed_bound (hj : 3 ≤ j) (hb : |b| ≤ 1) (m : ℤ) :
    |crossOp (deltaLine (W j)) (deltaLine (V j)) (summand j b m)| ≤ 256*population j := by
  rw [show 256*(population j:ℝ) = 8*(((W j:ℝ)+1)*(8*(((V j:ℝ)+1)*2))) by
    linarith [population_area j]]
  unfold crossOp
  refine lineDelta_bound (by unfold W; omega) _ _ fun x a =>
    lineDelta_bound (by unfold V; omega) _ _ fun y d => ?_
  rw [summand,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (wave_abs hj _)).trans (gated_abs j hb _ _)

theorem cost_second_abs (hj : 3 ≤ j) (p : Params j) (m : ℤ) :
    |cost p (m+X j) + cost p (m-X j) - 2*cost p m| ≤ 100000 := by
  have h := mixed_bound hj (p.bRange hj).2.2 m
  rw [mixed_frame] at h
  have hc := (coeff_bounds hj p).1
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hc.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hc.le
  have h₃ := cost_dist hj p m 2
  have h₄ := cost_dist hj p (m-X j) 2
  rw [show m-X j+2=m+(2-X j) by ring] at h₄
  norm_num [abs_le] at h₃ h₄
  simp only [cost_frame hj] at h₃ h₄ ⊢
  rw [abs_le]
  constructor <;> linarith [coeffUpper hj p]

end Separation.Square.InfiniteJumps.Grid
