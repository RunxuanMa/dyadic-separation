import Separation.JumpGridMoment

/-! # First and second moment bounds in each coarse block -/
noncomputable section
namespace Separation.Square.JumpWeights.GridMoment
open Finset
variable {k : ℕ}

private lemma sum_linear (x y : ℝ) (a : Fin 2) (k : ℕ) :
    ∑ u : Cell k, (x + y*shift (u a)) = (k:ℝ)^2*x := by
  rw [sum_add_distrib, ← mul_sum, shift_sum]
  simp

private lemma sum_square (x y : ℝ) (a : Fin 2) (hk : 0 < k) :
    ∑ u : Cell k, (x + y*shift (u a))^2 =
      (k:ℝ)^2*x^2 + y^2*((k:ℝ)^2 - 1)/768 := by
  have he (u : Cell k) : (x + y*shift (u a))^2 =
      x^2 + (2*x*y)*shift (u a) + y^2*shift (u a)^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib, sum_linear, ← mul_sum, shift_second hk]
  ring

theorem center_block (hk : 0 < k) (i : Cell 8) :
    (k:ℝ)^2*‖center-grid 8 i‖ ≤
      ∑ u : Cell k, ‖center-grid (8*k) (refineCell k (i,u))‖ := by
  have he : ∑ u : Cell k, (center-grid (8*k) (refineCell k (i,u))) =
      (k:ℝ)^2 • (center-grid 8 i) := by
    ext a
    let p := PiLp.projₗ 2 (𝕜 := ℝ) (fun _ : Fin 2 => ℝ) a
    change p (∑ u : Cell k, (center-grid (8*k) (refineCell k (i,u)))) =
      p ((k:ℝ)^2 • (center-grid 8 i))
    rw [map_sum, map_smul]
    change ∑ u : Cell k, (center-grid (8*k) (refineCell k (i,u))) a =
      (k:ℝ)^2 * (center-grid 8 i) a
    simp only [PiLp.sub_apply, refine_axis hk, ← sub_sub, sum_sub_distrib, shift_sum,
      sub_zero, sum_const, card_univ, card_cell, nsmul_eq_mul, Nat.cast_pow, mul_sub]
  have hu := norm_sum_le univ
    (fun u : Cell k => center-grid (8*k) (refineCell k (i,u)))
  rwa [he, norm_smul, Real.norm_of_nonneg (sq_nonneg _)] at hu

private lemma diff_square (hk : 0 < k) (i j : Cell 8) (a : Fin 2) :
    ∑ u : Cell k, ∑ v : Cell k,
      ((grid (8*k) (refineCell k (i,u))-grid (8*k) (refineCell k (j,v))) a)^2 =
      (k:ℝ)^4*((grid 8 i-grid 8 j) a)^2 + k^2*((k:ℝ)^2-1)/384 := by
  let x := (grid 8 i-grid 8 j) a
  have he (u v : Cell k) :
      (grid (8*k) (refineCell k (i,u))-grid (8*k) (refineCell k (j,v))) a =
        (x+1*shift (u a)) + (-1)*shift (v a) := by
    unfold x
    simp only [PiLp.sub_apply, refine_axis hk]
    ring
  simp_rw [he]
  rw [show (grid 8 i-grid 8 j) a = x from rfl]
  simp_rw [fun u : Cell k => sum_square (x + 1*shift (u a)) (-1) a hk]
  rw [sum_add_distrib, ← mul_sum, sum_square _ _ _ hk, sum_const, card_univ, card_cell,
    nsmul_eq_mul]
  push_cast
  ring

theorem pair_block (hk : 0 < k) (i j : Cell 8) :
    ∑ u : Cell k, ∑ v : Cell k,
      ‖grid (8*k) (refineCell k (i,u))-grid (8*k) (refineCell k (j,v))‖ ≤
      (k:ℝ)^4 * Real.sqrt (‖grid 8 i-grid 8 j‖^2 + 1/192) := by
  let f (p : Cell k × Cell k) :=
    ‖grid (8*k) (refineCell k (i,p.1))-grid (8*k) (refineCell k (j,p.2))‖
  have h2 : ∑ p, (f p)^2 ≤ (k:ℝ)^4 * (‖grid 8 i-grid 8 j‖^2 + 1/192) := by
    rw [Fintype.sum_prod_type]
    simp only [f, norm_eq, sum_add_distrib, diff_square hk]
    linarith only [sq_nonneg (k:ℝ)]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_prod, card_cell,
    nsmul_eq_mul, mul_one, Nat.cast_pow, ← pow_add] at hcs
  have hr : 0 ≤ ‖grid 8 i-grid 8 j‖^2 + 1/192 := by positivity
  rw [← Fintype.sum_prod_type f]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hr]
  have h' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (k:ℝ)^4 by positivity)
  exact hcs.trans (by simpa only [sq ((k:ℝ)^4), mul_assoc] using h')

end Separation.Square.JumpWeights.GridMoment
