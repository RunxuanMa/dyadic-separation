import Separation.JumpPotentialBase

/-! # An orthogonal frame and a quantitative triangle inequality -/
noncomputable section
namespace Separation.Square.Jump.Frame

def dot (d p : Plane) := d 0*p 0 + d 1*p 1
def det (d p : Plane) := d 0*p 1 - d 1*p 0
def para (d p : Plane) := dot d p / ‖d‖
def perp (d p : Plane) := det d p / ‖d‖

lemma gram (d p : Plane) : dot d p ^ 2 + det d p ^ 2 = ‖d‖^2 * ‖p‖^2 := by
  rw [norm_eq, norm_eq]
  unfold dot det
  ring

lemma distance {d : Plane} (hd : d ≠ 0) (p q z : Plane) :
    (para d (p-z) - para d (q-z))^2 + (perp d (p-z) - perp d (q-z))^2 =
      ‖p-q‖^2 := by
  have h₁ : dot d (p-z) - dot d (q-z) = dot d (p-q) := by
    simp only [dot,PiLp.sub_apply]
    ring
  have h₂ : det d (p-z) - det d (q-z) = det d (p-q) := by
    simp only [det,PiLp.sub_apply]
    ring
  unfold para perp
  rw [← sub_div, ← sub_div, h₁, h₂, div_pow, div_pow, ← add_div, gram]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hd))

lemma para_bound {d : Plane} (hd : d ≠ 0) {p z : Plane} (hp : Inside p)
    (hz : Inside z) : |para d (p-z)| ≤ 2 := by
  have h := distance hd p z z
  rw [sub_self,show para d 0 = 0 by simp [para,dot],
    show perp d 0 = 0 by simp [perp,det],sub_zero,sub_zero] at h
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h.le.trans
    (pow_le_pow_left₀ (norm_nonneg _) (diameter hp hz) 2))

private lemma triangle_gap (a b : Plane) (ha : ‖a‖ ≤ 2) (hb : ‖b‖ ≤ 2) :
    ‖a+b‖ + (det a b)^2/32 ≤ ‖a‖ + ‖b‖ := by
  have hg : (‖a‖*‖b‖ - dot a b)*(‖a‖*‖b‖ + dot a b) = det a b ^ 2 := by
    linarith only [gram a b]
  have hu : dot a b ≤ ‖a‖*‖b‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith only [gram a b, sq_nonneg (det a b)]
  have h₁ : ‖a‖*‖b‖ + dot a b ≤ 8 := by
    linarith only [hu,mul_le_mul ha hb (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)]
  have h₂ : (‖a‖+‖b‖ - ‖a+b‖)*(‖a‖+‖b‖ + ‖a+b‖) = 2*(‖a‖*‖b‖ - dot a b) := by
    have hh : ‖a+b‖^2 = ‖a‖^2 + ‖b‖^2 + 2*dot a b := by
      simp only [norm_eq, PiLp.add_apply, dot]
      ring
    linarith only [hh]
  have h₃ : ‖a‖+‖b‖ + ‖a+b‖ ≤ 8 := by linarith only [ha,hb,norm_add_le a b]
  linarith only [hg,h₂,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr (norm_add_le a b))]

theorem midpoint_gap {p y z : Plane} (hp : Inside p) (hy : Inside y) (hz : Inside z) :
    ‖(1/2:ℝ) • (y+z) - p‖ + (det (y-z) (p-z))^2/64 ≤
      (‖y-p‖ + ‖z-p‖)/2 := by
  have hm : (1/2:ℝ) • (y+z) - p = (1/2:ℝ) • ((y-p)+(z-p)) := by
    rw [show (y-p)+(z-p) = y+z - (2:ℝ) • p by rw [two_smul];abel,
      smul_sub, smul_smul, show (1/2:ℝ)*2=1 by norm_num, one_smul]
  have he : det (y-p) (z-p) = -det (y-z) (p-z) := by
    simp only [det,PiLp.sub_apply]
    ring
  have h := triangle_gap _ _ (diameter hy hp) (diameter hz hp)
  rw [he, neg_sq] at h
  rw [hm, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [h]

end Separation.Square.Jump.Frame
