import Separation.JumpGridTable
import Separation.JumpGridMoment

/-! # Converting the integral distance certificates to grid energy estimates -/
noncomputable section
namespace Separation.Square.JumpWeights.GridTable
open Finset GridMoment

private lemma lower_entry (i j : Fin 8) :
    (centerFloor i j : ℝ) ≤ 4096*‖center - grid 8 ![i,j]‖ := by
  have h : (centerFloor i j : ℝ)^2 ≤
      65536*((gap (2*i.val) 7 : ℝ)^2+(gap (2*j.val) 7 : ℝ)^2) := by
    exact_mod_cast valid_center i j
  rw [gap_sq,gap_sq] at h
  push_cast at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,norm_eq]
  change _ ≤ (4096:ℝ)^2*((1/2-((i.val:ℝ)+1/2)/((8:ℕ):ℝ))^2+
    (1/2-((j.val:ℝ)+1/2)/((8:ℕ):ℝ))^2)
  push_cast
  linarith only [h]

theorem center_coarse : 64*(38/100:ℝ) ≤ ∑ i : Cell 8, ‖center - grid 8 i‖ := by
  have h : (∑ i : Fin 8, ∑ j : Fin 8, (centerFloor i j : ℝ)) = 99704 := by
    exact_mod_cast center_total
  have hu := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => lower_entry i j
  simp only [h,← mul_sum] at hu
  rw [sum_axis]
  linarith only [hu]

private def cost (x y : Cell 8) : ℕ := pairCeil (gap (x 0) (y 0)) (gap (x 1) (y 1))

private lemma upper_entry (x y : Cell 8) :
    768*Real.sqrt (‖grid 8 x-grid 8 y‖^2 + 1/192) ≤ (cost x y:ℝ) := by
  have h : 3072*(3*(gap (x 0) (y 0) : ℝ)^2+3*(gap (x 1) (y 1) : ℝ)^2+1) ≤
      (cost x y:ℝ)^2 := by
    have hh : 3072*(3*gap (x 0) (y 0)^2+3*gap (x 1) (y 1)^2+1) ≤ (cost x y)^2 :=
      valid_pair ⟨_,gap_lt (x 0) (y 0)⟩ ⟨_,gap_lt (x 1) (y 1)⟩
    exact_mod_cast hh
  rw [gap_sq,gap_sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),norm_eq]
  change 768^2*(((((x 0).val:ℝ)+1/2)/((8:ℕ):ℝ)-(((y 0).val:ℝ)+1/2)/((8:ℕ):ℝ))^2+
      ((((x 1).val:ℝ)+1/2)/((8:ℕ):ℝ)-(((y 1).val:ℝ)+1/2)/((8:ℕ):ℝ))^2+1/192) ≤ _
  push_cast
  linarith only [h]

private lemma total_cost : ∑ x, ∑ y, cost x y = 1651996 := by
  let f (d : ℕ) := ∑ j : Fin 8, count j * pairCeil d j
  have h (i k : Fin 8) : ∑ j : Fin 8, ∑ l : Fin 8, cost ![i,j] ![k,l] = f (gap i k) :=
    gap_sum (pairCeil (gap i k))
  rw [sum_axis]
  simp_rw [sum_axis (f := cost _)]
  calc
    _ = ∑ i : Fin 8, ∑ k : Fin 8, f (gap i k) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun k _ => h i k
    _ = 1651996 := by
      rw [gap_sum f]
      simp only [f,mul_sum,← mul_assoc]
      exact pair_total

theorem pair_coarse :
    ∑ i : Cell 8, ∑ j : Cell 8, Real.sqrt (‖grid 8 i-grid 8 j‖^2 + 1/192) ≤
      4096*(53/100:ℝ) := by
  have h : (∑ i, ∑ j, (cost i j : ℝ)) = 1651996 := by exact_mod_cast total_cost
  have hu := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => upper_entry i j
  simp only [h,← mul_sum] at hu
  linarith only [hu]

end Separation.Square.JumpWeights.GridTable
