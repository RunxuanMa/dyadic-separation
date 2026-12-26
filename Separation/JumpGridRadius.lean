import Separation.JumpGridPacking

/-! # A quantitative estimate for expansion of reflected pairs -/
noncomputable section
namespace Separation.Square.JumpGrid

private lemma rad_sq (x b : ℝ) : radius x b ^ 2 = x^2 + b^2 :=
  Real.sq_sqrt (by positivity)

private lemma rad_nonneg (x b : ℝ) : 0 ≤ radius x b := Real.sqrt_nonneg _

private lemma rad_bound {x b : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    radius x b ≤ 2 := by
  nlinarith [rad_sq x b,mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2),
    mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hb.2)]

private lemma slope_mono {x y : ℝ} (h : x ≤ y) (b : ℝ) :
    x / radius x b ≤ y / radius y b := by
  have r := rad_nonneg x b
  have s := rad_nonneg y b
  rcases r.eq_or_lt with hr | hr
  · have he : x = 0 := by nlinarith [rad_sq x b,sq_nonneg b]
    rw [he,zero_div]
    exact div_nonneg (he ▸ h) s
  rcases s.eq_or_lt with hs | hs
  · have he : y = 0 := by nlinarith [rad_sq y b,sq_nonneg b]
    rw [he,zero_div]
    exact div_nonpos_of_nonpos_of_nonneg (he ▸ h) r
  rw [div_le_div_iff₀ hr hs]
  have hid : (y * radius x b)^2 - (x * radius y b)^2 = (y^2-x^2)*b^2 := by
    rw [mul_pow,mul_pow,rad_sq,rad_sq]
    ring
  rcases le_total 0 x with hx|hx
  · have h1 := mul_nonneg (h.trans' hx) r
    have h2 := mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx h 2)) (sq_nonneg b)
    nlinarith only [hid,h1,h2]
  rcases le_total 0 y with hy|hy
  · exact (mul_nonpos_of_nonpos_of_nonneg hx s).trans (mul_nonneg hy r)
  have h1 := mul_nonpos_of_nonpos_of_nonneg hx s
  have h2 := mul_nonpos_of_nonpos_of_nonneg (show y^2-x^2 ≤ 0 by nlinarith) (sq_nonneg b)
  nlinarith only [hid,h1,h2]

/-- Uniform quadratic remainder, including the origin with subgradient zero. -/
private lemma tangent_bound {x b d : ℝ} (hx : -1 ≤ x ∧ x ≤ 1)
    (hy : -1 ≤ x+d ∧ x+d ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    radius x b + d * (x / radius x b) + d^2*b^2/16 ≤ radius (x+d) b := by
  let r := radius x b
  let s := radius (x+d) b
  have hr : 0 ≤ r := rad_nonneg _ _
  have hs : 0 ≤ s := rad_nonneg _ _
  have hr' : r ≤ 2 := rad_bound hx hb
  have hs' : s ≤ 2 := rad_bound hy hb
  have h1 : r^2 = x^2+b^2 := rad_sq _ _
  have h2 : s^2 = (x+d)^2+b^2 := rad_sq _ _
  change r + d*(x/r) + d^2*b^2/16 ≤ s
  rcases hr.eq_or_lt with he|hp
  · have hz : b = 0 := by nlinarith [sq_nonneg x]
    rw [← he,hz]
    simpa using hs
  have hid : (r*s)^2 - (r^2 + d*x)^2 = d^2*b^2 := by
    rw [mul_pow,h1,h2]
    ring
  have hn := mul_nonneg (sq_nonneg d) (sq_nonneg b)
  have hlo : 0 ≤ r*s-(r^2+d*x) := by nlinarith only [mul_nonneg hr hs,hid,hn]
  have hhi : r*s+(r^2+d*x) ≤ 8 := by
    nlinarith only [hlo,mul_le_mul hr' hs' hs (by norm_num : (0:ℝ) ≤ 2)]
  have hid' : (r*s-(r^2+d*x)) * (r*s+(r^2+d*x)) = d^2*b^2 := by
    linarith only [hid]
  have h3 := mul_le_mul_of_nonneg_left hhi hlo
  rw [hid'] at h3
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,add_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
  linarith only [h3,mul_le_mul_of_nonneg_left hr' hn]

lemma reflected_gain {u d z b : ℝ} (hu : u ≤ 1/2) (hd : 0 ≤ d) (hl : d ≤ u)
    (hz : 0 ≤ z ∧ z ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) :
    radius (u-z) b + radius (1-u-z) b + d^2*b^2/8 ≤
      radius (u-d-z) b + radius (1-(u-d)-z) b := by
  have h1 := tangent_bound (x := u-z) (d := -d) ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ hb
  have h2 := tangent_bound (x := 1-u-z) (d := d) ⟨by linarith,by linarith⟩
    ⟨by linarith,by linarith⟩ hb
  rw [show u-z + -d = u-d-z by ring] at h1
  rw [show 1-u-z+d = 1-(u-d)-z by ring] at h2
  linarith only [h1,h2,mul_le_mul_of_nonneg_left
    (slope_mono (by linarith : u-z ≤ 1-u-z) b) hd]

end Separation.Square.JumpGrid
