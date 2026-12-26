import Separation.JumpUniform

/-! # Moments of the fine cells in a fixed coarse block -/
noncomputable section
namespace Separation.Square.JumpWeights.GridMoment
open Finset
variable {k : ℕ}

/-- Refine each of the coarse blocks by k subdivisions per axis. -/
def refineCell (k : ℕ) : Cell 8 × Cell k ≃ Cell (8*k) where
  toFun p a := finProdFinEquiv (p.1 a, p.2 a)
  invFun x := (fun a => (finProdFinEquiv.symm (x a)).1,
               fun a => (finProdFinEquiv.symm (x a)).2)
  left_inv p := by simp
  right_inv x := by funext a; exact finProdFinEquiv.apply_symm_apply (x a)

def shift (i : Fin k) : ℝ := (i.val + (1:ℝ)/2 - k/2)/(8*k)

theorem refine_axis (hk : 0 < k) (i : Cell 8) (u : Cell k) (a : Fin 2) :
    grid (8*k) (refineCell k (i,u)) a = grid 8 i a + shift (u a) := by
  change (((finProdFinEquiv (i a,u a)).val:ℝ) + 1/2) / ((8*k:ℕ):ℝ) =
    ((i a).val + (1:ℝ)/2) / ((8:ℕ):ℝ) + _
  rw [finProdFinEquiv_apply_val]
  unfold shift
  push_cast
  field_simp
  ring

theorem sum_axis {M : Type*} [AddCommMonoid M] (f : Cell k → M) :
    ∑ u, f u = ∑ i : Fin k, ∑ j : Fin k, f ![i,j] := by
  rw [← (finTwoArrowEquiv (Fin k)).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem sum_coord (a : Fin 2) (f : Fin k → ℝ) :
    ∑ u : Cell k, f (u a) = k * ∑ i, f i := by
  rw [sum_axis]
  fin_cases a
  · change ∑ i : Fin k, ∑ _j : Fin k, f i = _
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sum]
  change ∑ _i : Fin k, ∑ j : Fin k, f j = _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma first (k : ℕ) : ∑ i : Fin k, (i.val : ℝ) = (k:ℝ)*(k-1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

private lemma second (k : ℕ) :
    ∑ i : Fin k, (i.val : ℝ)^2 = (k:ℝ)*(k-1)*(2*k-1)/6 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (i:ℝ)^2)]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    push_cast
    ring

theorem shift_sum (k : ℕ) (a : Fin 2) : ∑ u : Cell k, shift (u a) = 0 := by
  rw [sum_coord a (@shift k)]
  unfold shift
  rw [← sum_div, sum_sub_distrib, sum_add_distrib, first]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem shift_second (hk : 0 < k) (a : Fin 2) :
    ∑ u : Cell k, shift (u a)^2 = ((k:ℝ)^2-1)/768 := by
  rw [sum_coord a (fun i => shift i ^ 2)]
  have he (i : Fin k) : shift i ^ 2 =
      ((i.val:ℝ)^2 + (1-k)*i.val + ((1-(k:ℝ))/2)^2)/(8*k:ℝ)^2 := by
    unfold shift
    rw [div_pow]
    congr 1
    ring
  simp_rw [he]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum, first, second]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

end Separation.Square.JumpWeights.GridMoment
