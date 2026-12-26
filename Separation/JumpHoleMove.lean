import Separation.JumpHoleTrace

/-! # An inward movement with controlled radial separation

When ranks a>b are assigned in order of increasing distance to a hole, the
squared ranks satisfy (a²-b²)² ≥ a²+b². The resulting offsets open all
contacts incident to moved sites, including contacts among the sites moved.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance
open scoped Classical

def inward (z p : Plane) (u : ℝ) := z + (1-u) • (p-z)

lemma inward_inside {p z : Plane} (hp : Inside p) (hz : Inside z)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : Inside (inward z p u) := by
  intro k
  change 0 ≤ z k+(1-u)*(p k-z k) ∧ z k+(1-u)*(p k-z k) ≤ 1
  constructor
  · linarith only [mul_nonneg hu (hz k).1,mul_nonneg (sub_nonneg.mpr hu') (hp k).1]
  linarith only [mul_le_mul_of_nonneg_left (hz k).2 hu,
    mul_le_mul_of_nonneg_left (hp k).2 (sub_nonneg.mpr hu')]

lemma inward_dist (z p : Plane) {u : ℝ} (hu : 0 ≤ u) :
    ‖p-inward z p u‖ = u * ‖p-z‖ := by
  rw [inward,show p-(z+(1-u) • (p-z)) = u • (p-z) by
    rw [sub_smul,one_smul];abel]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hu]

private lemma inward_sq (p q z : Plane) {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    ‖inward z p u-inward z q v‖^2 = (1-u)*(1-v)*‖p-q‖^2 +
      (u-v)*(1-v)*(‖q-z‖^2-‖p-z‖^2) + (u-v)^2*‖p-z‖^2 := by
  unfold inward
  rw [add_sub_add_left_eq_sub,norm_sub_sq_real,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu),
    abs_of_nonneg (sub_nonneg.mpr hv),real_inner_smul_left,real_inner_smul_right,
    show p-q = (p-z)-(q-z) by abel,norm_sub_sq_real (p-z)]
  ring

private lemma inward_offset {a b s r t : ℝ} (hb : 0 ≤ b) (hab : b < a)
    (hd : a+b ≤ (a-b)^2) (hr : 0 < r) (hs : t^2/r^2 < s) :
    (a*s+b*s)*t^2 < (a*s-b*s)^2*r^2 := by
  have he := (div_lt_iff₀ (sq_pos_of_pos hr)).mp hs
  have hs₀ : 0 < s := (div_nonneg (sq_nonneg _) (sq_nonneg _)).trans_lt hs
  calc
    _ < (a*s+b*s)*(s*r^2) := mul_lt_mul_of_pos_left he
      (by rw [← add_mul];exact mul_pos (by linarith) hs₀)
    _ = (a+b)*(s^2*r^2) := by ring
    _ ≤ (a-b)^2*(s^2*r^2) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by ring

lemma inward_sep {p q z : Plane} {a b s r t : ℝ} (ht : 0 < t)
    (hsep : t^2 ≤ ‖p-q‖^2) (hr : 0 < r) (hrp : r ≤ ‖p-z‖) (hpq : ‖p-z‖ ≤ ‖q-z‖)
    (hs : t^2/r^2 < s) (hb : 0 ≤ b) (hab : b < a) (hd : a+b ≤ (a-b)^2)
    (ha : a*s ≤ 1) :
    t < ‖inward z p (a*s)-inward z q (b*s)‖ := by
  have hs₀ : 0 < s := (by positivity : 0 < t^2/r^2).trans hs
  have ha₀ := hb.trans hab.le
  have hu := mul_le_mul_of_nonneg_right hab.le hs₀.le
  have hv := hu.trans ha
  have h₁ := mul_le_mul_of_nonneg_left hsep
    (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hv))
  have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv))
    (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hpq 2))
  have h₃ := (inward_offset hb hab hd hr hs).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hrp 2) (sq_nonneg _))
  have h₄ : 0 ≤ a*s*(b*s)*t^2 := by positivity
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  rw [inward_sq _ _ _ ha hv]
  linarith only [h₁,h₂,h₃,h₄]

lemma rank_spacing {i j : ℕ} (h : j < i) :
    (i:ℝ)^2+(j:ℝ)^2 ≤ ((i:ℝ)^2-(j:ℝ)^2)^2 := by
  have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
  have hh : (i:ℝ)+j ≤ (i:ℝ)^2-(j:ℝ)^2 := by
    linarith only [mul_nonneg (show 0 ≤ (i:ℝ)-j-1 by linarith)
      (show 0 ≤ (i:ℝ)+j by positivity)]
  exact le_trans (by nlinarith [show 0 ≤ (i:ℝ)*j by positivity] :
    (i:ℝ)^2+(j:ℝ)^2 ≤ ((i:ℝ)+j)^2) (pow_le_pow_left₀ (by positivity) hh 2)

end Separation.Square.Jump
