import Separation.JumpEnergyBase

/-! # Signed distance energy on an interval

Moving the leftmost atoms to the next occupied point removes one cut metric.
The energy of that cut is at most half the squared total mass, by the square
of the imbalance of the signed weights on the two sides.
-/

noncomputable section
namespace Separation.Square.JumpEnergy
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

private lemma square_mass (p : ι → ℝ) :
    (∑ i, p i)^2 = ∑ i, ∑ j, p i * p j := by
  rw [sq, sum_mul]
  exact sum_congr rfl fun i _ => mul_sum _ _ _

private lemma cut_identity {x y d : ι → ℝ} {r : ℝ}
    (h : ∀ i j, |x i - x j| = |y i - y j| + r * (1 - d i*d j)) (w : ι → ℝ) :
    ∑ i, ∑ j, w i*w j*|x i-x j| =
      (∑ i, ∑ j, w i*w j*|y i-y j|) + r*((∑ i, w i)^2 - (∑ i, w i*d i)^2) := by
  rw [square_mass, square_mass]
  simp only [← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h]
  ring

theorem line_bound {x : ι → ℝ} (w : ι → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ i, a ≤ x i ∧ x i ≤ b) :
    ∑ i, ∑ j, w i*w j*|x i-x j| ≤ (b-a)/2*(∑ i, w i)^2 := by
  generalize hs : univ.filter (fun i => a < x i) = s
  induction s using Finset.strongInductionOn generalizing a x with
  | _ s ih =>
    have hm (i : ι) : i ∈ s ↔ a < x i := by simp [← hs]
    rcases s.eq_empty_or_nonempty with he|hne
    · have hf (i : ι) : x i = a := by
        refine le_antisymm (le_of_not_gt ?_) (hx i).1
        intro hi
        have := (hm i).mpr hi
        simp [he] at this
      simp only [hf, sub_self, abs_zero, mul_zero, sum_const_zero]
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr hab) (by norm_num)) (sq_nonneg _)
    obtain ⟨k,hk,hmin⟩ := exists_min_image s x hne
    have haa := (hm k).mp hk
    let y (i : ι) := max (x k) (x i)
    let d (i : ι) : ℝ := if x i = a then 1 else -1
    have hv (i : ι) (hi : x i ≠ a) : x k ≤ x i :=
      hmin i ((hm i).mpr (lt_of_le_of_ne (hx i).1 hi.symm))
    have hcut (i j : ι) : |x i-x j| = |y i-y j| + (x k-a)/2 * (1 - d i*d j) := by
      unfold y d
      by_cases hi : x i = a <;> by_cases hj : x j = a
      · simp [hi, hj]
      · have hg := hv j hj
        rw [if_pos hi, if_neg hj, hi, max_eq_left haa.le, max_eq_right hg,
          abs_of_nonpos (sub_nonpos.mpr (haa.le.trans hg)), abs_of_nonpos (sub_nonpos.mpr hg)]
        ring
      · have hg := hv i hi
        rw [if_neg hi, if_pos hj, hj, max_eq_right hg, max_eq_left haa.le,
          abs_of_nonneg (sub_nonneg.mpr (haa.le.trans hg)), abs_of_nonneg (sub_nonneg.mpr hg)]
        ring
      · simp [hi, hj, max_eq_right (hv i hi), max_eq_right (hv j hj)]
    have hsub : univ.filter (fun i => x k < y i) ⊂ s := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨k, hk, ?_⟩
      · intro i hi
        have ht : x k < x i := by simpa [y] using hi
        exact (hm i).mpr (haa.trans ht)
      simp [y]
    have hy (i : ι) : x k ≤ y i ∧ y i ≤ b :=
      ⟨le_max_left _ _, max_le (hx k).2 (hx i).2⟩
    have hnew := ih _ hsub (x := y) (a := x k) (hx k).2 hy rfl
    rw [cut_identity hcut]
    linarith only [hnew, mul_nonneg (sub_nonneg.mpr haa.le) (sq_nonneg (∑ i, w i*d i))]

end Separation.Square.JumpEnergy
