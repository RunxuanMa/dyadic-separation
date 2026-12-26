import Separation.JumpTiltCover
import Separation.JumpGrowth

/-! # Global amplification of the three-point estimate

The same band and the same error bound work for all samples. The
whole-band supporting slopes need a larger error allowance than local
turns do. The two margins and the original comparison cost 3e in total.
-/
noncomputable section
namespace Separation.Square.Jump
open Filter Set Topology JumpMesh

def toll (n : ℕ) (C : ℝ) := 2*(C/Real.sqrt n)*(n:ℝ)^2

def Curve (n : ℕ) (d a b κ C : ℝ) :=
  ∀ x w : ℝ, 0 < w → a ≤ x-w → x+w ≤ b →
    κ*w^2*(n:ℝ)^2/2 ≤ toll n C + 2*value n (x*d) -
      value n ((x-w)*d) - value n ((x+w)*d)

variable {n : ℕ} {d a b κ C x w ρ : ℝ}

theorem curve_exists (hd : Density ρ) :
    ∃ a b κ C : ℝ, 1/2 < a ∧ a < b ∧ b < 1 ∧ 0 < κ ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, Curve n (step ρ n) a b κ C := by
  obtain ⟨s₀,k,h₀,h₁,hk,hc⟩ := benchmark_bend
  obtain ⟨A,hAA,hA'⟩ := exists_between (max_lt h₁ (by norm_num : (1:ℝ)/2 < 1))
  obtain ⟨hA,hhalf⟩ := max_lt_iff.mp hAA
  obtain ⟨b,hb,hb'⟩ := exists_between hA'
  have hA₀ := h₀.trans hA
  refine ⟨A,b,k,approxConstant ρ A,hhalf,hb,hb',hk,by unfold approxConstant;positivity,?_⟩
  filter_upwards [eventually_small hd.1,eventually_ge_atTop 2,hc] with n hs hn h
  intro x w hw hl hr
  have hn₀ : 0 < n := by omega
  have hcurve := h A b hA hb' x w hw hl hr
  have e := fun s => @approximation n s A ρ hd hn hs hA₀
  have el := (abs_le.mp (e _ hl (by linarith))).2
  have em := (abs_le.mp (e x (by linarith) (by linarith))).1
  have er := (abs_le.mp (e (x+w) (by linarith) (by linarith))).2
  have hcost : k*w^2 - 4*(approxConstant ρ A/Real.sqrt n) ≤
      2*scaled n (step ρ n) x - scaled n (step ρ n) (x-w) - scaled n (step ρ n) (x+w) :=
    by linarith only [el,em,er,hcurve]
  unfold scaled at hcost
  rw [← mul_div_assoc (2:ℝ),← sub_div,← sub_div,le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)] at hcost
  unfold toll
  linarith only [hcost]

theorem Curve.mid_error (h : Curve n d a b κ C) (hd : 0 < d) (hk : 0 < κ) :
    MidError (value n) (a*d) (b*d) (toll n C) := by
  intro u hu v hv huv
  let x := (u+v)/2/d
  let w := (v-u)/2/d
  have hw : 0 < w := by unfold w;have := sub_pos.mpr huv;positivity
  have hl : (x-w)*d = u := by unfold x w;field_simp;ring
  have hr : (x+w)*d = v := by unfold x w;field_simp;ring
  have hm : x*d = (u+v)/2 := div_mul_cancel₀ _ hd.ne'
  have hb := h x w hw
    ((mul_le_mul_iff_left₀ hd).mp (hl.symm ▸ hu.1))
    ((mul_le_mul_iff_left₀ hd).mp (hr.symm ▸ hv.2))
  rw [hl,hr,hm] at hb
  linarith only [hb,show 0 ≤ κ*w^2*(n:ℝ)^2/2 by positivity]

theorem Curve.barrier (h : Curve n d a b κ C) (hn : 2 ≤ n) (hd : 0 < d)
    (ha : 0 < a) (hD : Room n (b*d)) (hk : 0 < κ) (hC : 0 < C)
    (hw : 0 < w) (hl : a ≤ x-w) (hr : x+w ≤ b)
    (hj : ∀ t ∈ Ioo ((x-w)*d) ((x+w)*d), exposed n (a*d) (b*d) t → ¬ Event n t)
    (hv : ∀ t ∈ Ioo ((x-w)*d) ((x+w)*d), exposed n (a*d) (b*d) t → ¬ vertical n t) :
    κ*w^2 ≤ 4*((3*C)/Real.sqrt n) +
      2*w*d*exposedPart n (a*d) (b*d) ((x-w)*d) ((x+w)*d)/(n:ℝ)^2 := by
  have hn₀ : 0 < n := by omega
  have he : 0 ≤ toll n C := by unfold toll; positivity
  have h' := tilt_loss hn (mul_pos ha hd) hD (mul_le_mul_of_nonneg_right hl hd.le)
    (m := x*d) (by linarith [mul_pos hw hd]) (by linarith [mul_pos hw hd])
    (mul_le_mul_of_nonneg_right hr hd.le) he (h.mid_error hd hk) hj hv
  rw [show x*d-(x-w)*d = w*d by ring, show (x+w)*d-x*d = w*d by ring,
    ← sub_div,div_le_iff₀ (mul_pos hw hd)] at h'
  have hh := h x w hw hl hr
  unfold toll at hh h'
  rw [mul_div_assoc (3:ℝ) C,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < (n:ℝ)^2)]
  linarith only [hh,h']

end Separation.Square.Jump
