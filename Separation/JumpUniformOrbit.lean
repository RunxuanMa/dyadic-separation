import Separation.JumpUniform

/-! # A uniform quadratic gap in the potential at the center

Pair each grid point with its opposite. The triangle inequality is strict
by an amount controlled by the squared determinant. Quarter turns convert
the determinant sum into a product of squared norms.
-/
noncomputable section
namespace Separation.Square.JumpWeights
open Finset

private lemma unit_radius {p : Plane} (hp : Inside p) : ‖p-center‖ ≤ 1 := by
  have bound (a : Fin 2) : ((p-center) a)^2 ≤ (1/2:ℝ)^2 := by
    change (p a - (1:ℝ)/2)^2 ≤ _
    exact sq_le_sq' (by linarith [(hp a).1]) (by linarith [(hp a).2])
  nlinarith only [norm_eq (p-center),bound 0,bound 1]

private def detSq (x z : Plane) : ℝ := (x 0*z 1 - x 1*z 0)^2

private lemma pair_bound {x z : Plane} (hx : ‖x‖ ≤ 1) (hz : ‖z‖ ≤ 1) :
    2*‖z‖ + detSq x z / 4 ≤ ‖x-z‖ + ‖x+z‖ := by
  let A := ‖x-z‖
  let B := ‖x+z‖
  let r := ‖z‖
  let u := ‖x‖
  let v := r^2-u^2
  have ha : A ≤ 2 := (norm_sub_le x z).trans (by linarith)
  have hb : B ≤ 2 := (norm_add_le x z).trans (by linarith)
  have hr : r ≤ 1 := hz
  have hr₀ : 0 ≤ r := norm_nonneg _
  have hp : 0 ≤ A*B := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h₁ : A^2+B^2 = 2*r^2+2*u^2 := by
    simp only [A,B,r,u,norm_eq,PiLp.sub_apply,PiLp.add_apply]
    ring
  have h₂ : (A*B)^2-v^2 = 4*detSq x z := by
    rw [mul_pow]
    simp only [v,A,B,r,u,norm_eq,PiLp.sub_apply,PiLp.add_apply,detSq]
    ring
  have h₃ : 0 ≤ detSq x z := sq_nonneg _
  have h₄ : 0 ≤ A*B-v := by nlinarith only [hp,h₂,h₃]
  have h₅ : A*B+v ≤ 5 := by
    have h := mul_le_mul ha hb (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
    unfold v
    nlinarith only [h,sq_nonneg u,pow_le_pow_left₀ hr₀ hr 2]
  have h₆ : 4*detSq x z ≤ (A*B-v)*5 := by
    linarith only [mul_le_mul_of_nonneg_left h₅ h₄,h₂]
  have h₇ : 0 ≤ A+B-2*r := by
    have h := norm_sub_le (x+z) (x-z)
    have he : (x+z)-(x-z) = (2:ℝ) • z := by rw [two_smul];abel
    rw [he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
    unfold A B r
    linarith only [h]
  have h₈ := mul_le_mul_of_nonneg_left (show A+B+2*r ≤ 6 by linarith) h₇
  change 2*r + detSq x z / 4 ≤ A+B
  unfold v at h₆
  linarith only [h₆,h₇,h₈,h₁]

variable {m : ℕ}

private def opposite (m : ℕ) : Cell m ≃ Cell m where
  toFun j a := (j a).rev
  invFun j a := (j a).rev
  left_inv j := funext fun a => (j a).rev_rev
  right_inv j := funext fun a => (j a).rev_rev

private def rotate (m : ℕ) : Cell m ≃ Cell m where
  toFun j := ![(j 1).rev,j 0]
  invFun j := ![j 1,(j 0).rev]
  left_inv j := by funext a; fin_cases a <;> simp
  right_inv j := by funext a; fin_cases a <;> simp

private lemma rev_coordinate (i : Fin m) :
    ((i.rev.val:ℝ)+1/2)/m - 1/2 = -(((i.val:ℝ)+1/2)/m - 1/2) := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  rw [Fin.val_rev,Nat.cast_sub i.isLt,Nat.cast_succ]
  field_simp
  ring

private lemma opposite_grid (j : Cell m) :
    grid m (opposite m j) - center = -(grid m j-center) :=
  by ext a; exact rev_coordinate (j a)

private lemma rotate_det (x : Plane) (j : Cell m) :
    detSq x (grid m j-center) + detSq x (grid m (rotate m j)-center) =
      ‖x‖^2 * ‖grid m j-center‖^2 := by
  have h₀ : (grid m (rotate m j)-center) 0 = -(grid m j-center) 1 := rev_coordinate (j 1)
  have h₁ : (grid m (rotate m j)-center) 1 = (grid m j-center) 0 := rfl
  rw [detSq,detSq,h₀,h₁,norm_eq,norm_eq]
  ring

/-- A pointwise lower bound that needs no limiting integral. -/
theorem potential_quadratic (m : ℕ) (i : Cell m) :
    centerMean m + ‖grid m i-center‖^2 / 16 *
      (∑ j, prob (Cell m) j * ‖grid m j-center‖^2) ≤
      potential (grid m) (prob (Cell m)) i := by
  let x := grid m i-center
  let p := prob (Cell m)
  let f (j : Cell m) := p j * ‖grid m i - grid m j‖
  let g (j : Cell m) := p j * detSq x (grid m j-center)
  have h (j : Cell m) : 2*(p j * ‖center-grid m j‖) + g j / 4 ≤ f j + f (opposite m j) := by
    have hp : 0 ≤ p j := prob_nonneg (Cell m) j
    have hq := mul_le_mul_of_nonneg_left
      (pair_bound (unit_radius (grid_inside i)) (unit_radius (grid_inside j))) hp
    rw [sub_sub_sub_cancel_right,← sub_neg_eq_add _ (grid m j-center),← opposite_grid,
      sub_sub_sub_cancel_right,norm_sub_rev (grid m j) center] at hq
    have he : p (opposite m j) = p j := rfl
    unfold f g x
    rw [he]
    linarith only [hq]
  have hs := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_div,(opposite m).sum_comp] at hs
  have hg (j : Cell m) : g j + g (rotate m j) = ‖x‖^2 * (p j * ‖grid m j-center‖^2) := by
    have he : p (rotate m j) = p j := rfl
    unfold g
    rw [he,← mul_add,rotate_det]
    ring
  have hu := sum_congr (s₁ := univ) rfl fun j _ => hg j
  rw [sum_add_distrib,(rotate m).sum_comp,← mul_sum] at hu
  change centerMean m + ‖x‖^2 / 16 * (∑ j, p j * ‖grid m j-center‖^2) ≤ ∑ j, f j
  change 2*centerMean m + (∑ j,g j)/4 ≤ _ at hs
  linarith only [hs,hu]

theorem center_min (m : ℕ) (i : Cell m) :
    centerMean m ≤ potential (grid m) (prob (Cell m)) i :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
    (sum_nonneg fun j _ => mul_nonneg (prob_nonneg (Cell m) j) (sq_nonneg _))))
    (potential_quadratic m i)

theorem potential_lower (m : ℕ) (hc : 1/3 ≤ centerMean m) (i : Cell m) :
    centerMean m + ‖grid m i-center‖^2/192 ≤ potential (grid m) (prob (Cell m)) i := by
  have hm := Nat.zero_lt_of_lt (i 0).isLt
  have h (j : Cell m) : prob (Cell m) j * ‖center-grid m j‖ - prob (Cell m) j / 4 ≤
      prob (Cell m) j * ‖grid m j-center‖^2 := by
    rw [norm_sub_rev center]
    have hp : 0 ≤ prob (Cell m) j := prob_nonneg _ j
    linarith only [mul_nonneg hp (sq_nonneg (‖grid m j-center‖-1/2))]
  have hs := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_sub_distrib,← sum_div,sum_prob hm] at hs
  have h₂ : (1:ℝ)/12 ≤ ∑ j, prob (Cell m) j * ‖grid m j-center‖^2 := by
    unfold centerMean at hc
    linarith only [hc,hs]
  linarith only [potential_quadratic m i,mul_le_mul_of_nonneg_left h₂ (sq_nonneg (‖grid m i-center‖))]

theorem potential_upper (m : ℕ) (i : Cell m) :
    potential (grid m) (prob (Cell m)) i ≤ centerMean m + ‖grid m i-center‖ := by
  have h (j : Cell m) : prob (Cell m) j * ‖grid m i-grid m j‖ ≤
      prob (Cell m) j * ‖center-grid m j‖ + prob (Cell m) j * ‖grid m i-center‖ := by
    have hp : 0 ≤ prob (Cell m) j := prob_nonneg _ j
    linarith only [mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub (grid m i) center (grid m j)) hp]
  have hs := sum_le_sum (s := univ) fun j _ => h j
  rw [sum_add_distrib,← sum_mul,sum_prob (Nat.zero_lt_of_lt (i 0).isLt),one_mul] at hs
  exact hs

end Separation.Square.JumpWeights
