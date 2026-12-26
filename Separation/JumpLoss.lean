import Separation.JumpGrowth
import Separation.JumpSlopeCover

/-! # A quantitative test distinguishing jumps from small continuous turns

A finite slope loss is measured in the original spacing and objective units.
A turn with vertical right tangent is always separated out before summing.
-/
noncomputable section
namespace Separation.Square.Jump
open Filter Set Topology JumpMesh

def vertical (n : ℕ) (t : ℝ) : Prop :=
  Turn n t ∧ Tendsto (quotient n t) (𝓝[>] 0) atBot

def loss (n : ℕ) (u v : ℝ) :=
  ∑ t ∈ turnsIn n u v, (leftRate n t - rightRate n t)

private lemma chord_loss {n : ℕ} {x d w : ℝ} (hn : 2 ≤ n) (hd : 0 < d)
    (hw : 0 < w) (hx : 0 < x-w) (hr : Room n ((x+w)*d))
    (hj : ∀ t ∈ Ioo ((x-w)*d) ((x+w)*d), ¬ Event n t)
    (hv : ∀ t ∈ Ioo ((x-w)*d) ((x+w)*d), ¬ vertical n t) :
    2*scaled n d x-scaled n d (x-w)-scaled n d (x+w) ≤
      2*w*d*loss n ((x-w)*d) ((x+w)*d)/(n:ℝ)^2 := by
  have hw' : 0 < w*d := mul_pos hw hd
  have h := slope_loss_bound hn (mul_pos hx hd)
    (show (x-w)*d < x*d by linarith) (by linarith) hr hj (fun t ht he h => hv t ht ⟨he,h⟩)
  rw [show x*d-(x-w)*d = w*d by ring,show (x+w)*d-x*d = w*d by ring,
    ← sub_div,div_le_iff₀ hw'] at h
  unfold scaled loss
  rw [← mul_div_assoc,← sub_div,← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [h]) (sq_nonneg _)

/-- In a window without jumps or vertical turns, the *sum* of slope
losses, irrespective of their count, must carry the curvature deficit.
The same constants apply when the interval varies with n. -/
theorem loss_barrier {ρ : ℝ} (hd : Density ρ) :
    ∃ A κ C : ℝ, 0 < A ∧ A < 1 ∧ 0 < κ ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ x w : ℝ, 0 < w → A ≤ x-w → x+w < 1 →
      let d := step ρ n
      let u := (x-w)*d
      let v := (x+w)*d
      (∀ t ∈ Ioo u v, ¬ Event n t) → (∀ t ∈ Ioo u v, ¬ vertical n t) →
      κ*w^2 ≤ 4*(C/Real.sqrt n) + 2*w*d*loss n u v/(n:ℝ)^2 := by
  obtain ⟨s₀,k,h₀,h₁,hk,hc⟩ := benchmark_bend
  obtain ⟨A,hA,hA'⟩ := exists_between h₁
  have hA₀ := h₀.trans hA
  refine ⟨A,k,approxConstant ρ A,hA₀,hA',hk,by unfold approxConstant;positivity,?_⟩
  filter_upwards [eventually_small hd.1,eventually_ge_atTop 2,hc] with n hs hn h
  intro x w hw hl hr d u v hj hv
  have hn₀ : 0 < n := by omega
  have hcost := chord_loss hn (step_pos hd.1 hn₀) hw (hA₀.trans_le hl)
    (density_room hd hn₀ (by linarith : 0 < x+w) hr) hj hv
  have hcurve := h A (x+w) hA hr x w hw hl le_rfl
  have e := fun s => @approximation n s A ρ hd hn hs hA₀
  have el := (abs_le.mp (e _ hl (by linarith))).2
  have em := (abs_le.mp (e x (by linarith) (by linarith))).1
  have er := (abs_le.mp (e _ (by linarith) hr)).2
  unfold u v d
  linarith only [el,em,er,hcurve,hcost]

end Separation.Square.Jump
