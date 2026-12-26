import Separation.JumpPotentialBase
import Separation.JumpBall

/-! # Uniform second difference bound above the separation scale -/
noncomputable section
namespace Separation.Square.Jump
open Finset
open scoped Classical

private lemma difference_bound {a w : Plane} {R : ℝ} (hw : ‖w‖ ≤ R) :
    ‖a+w‖ + ‖a-w‖ - 2*‖a‖ ≤ 2*R ∧
    (‖a+w‖ + ‖a-w‖ - 2*‖a‖)*‖a‖ ≤ R^2 := by
  refine ⟨by linarith only [hw,norm_add_le a w,norm_sub_le a w],?_⟩
  have h : ‖a+w‖^2 + ‖a-w‖^2 = 2*(‖a‖^2 + ‖w‖^2) := by
    simp only [norm_eq,PiLp.add_apply,PiLp.sub_apply]
    ring
  linarith only [h,pow_le_pow_left₀ (norm_nonneg _) hw 2,
    sq_nonneg (‖a+w‖ - ‖a‖),sq_nonneg (‖a-w‖ - ‖a‖)]

/-- Halve the radius until the short-range estimate suffices.
Each outer annulus costs at most half the target for the full disk. -/
private lemma shell_sum {n : ℕ} {d f : Fin n → ℝ} {R : ℝ}
    (hR : 0 < R) (hd : ∀ i, d i ≤ 2)
    (hc : ∀ A : ℝ, R ≤ A → ((univ.filter (fun i => d i ≤ A)).card : ℝ) ≤ 1000000*n*A^2)
    (hs : ∀ i, f i ≤ 2*R) (hl : ∀ i, f i * d i ≤ R^2) :
    ∑ i, f i ≤ 16000000*n*R^2 := by
  let S (A : ℝ) := univ.filter (fun i => d i ≤ A)
  have bound (k : ℕ) (A : ℝ) (hA : R ≤ A) (hk : A ≤ (k:ℝ)*R) :
      ∑ i ∈ S A, f i ≤ 4000000*n*A*R^2 := by
    induction k generalizing A with
    | zero => simp only [Nat.cast_zero,zero_mul] at hk; linarith
    | succ k ih =>
      have hA' := hR.trans_le hA
      rcases le_or_gt A (2*R) with h|h
      · have hb := sum_le_card_nsmul (S A) f (2*R) (fun i _ => hs i)
        rw [nsmul_eq_mul] at hb
        refine hb.trans ((mul_le_mul_of_nonneg_right (hc A hA) (by positivity)).trans ?_)
        linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ n*A*R by positivity)]
      have hh := ih (A/2) (by linarith) (by push_cast at hk; linarith)
      have hsub : S (A/2) ⊆ S A := by
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans (by linarith)⟩
      have ho (i : Fin n) (hi : i ∈ S A \ S (A/2)) : f i ≤ 2*R^2/A := by
        have hi' : A/2 < d i := lt_of_not_ge (fun he =>
          (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,he⟩))
        rcases le_or_gt (f i) 0 with hfi|hfi
        · exact hfi.trans (by positivity)
        rw [le_div_iff₀ hA']
        linarith only [hl i,mul_le_mul_of_nonneg_left hi'.le hfi.le]
      have hb := sum_le_card_nsmul _ _ _ ho
      rw [nsmul_eq_mul] at hb
      have hn : ((S A \ S (A/2)).card : ℝ) ≤ 1000000*n*A^2 :=
        (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (hc A hA)
      have hsum := hb.trans (mul_le_mul_of_nonneg_right hn (by positivity))
      rw [← sum_sdiff hsub]
      refine (add_le_add hsum hh).trans_eq ?_
      field_simp
      ring
  rcases le_or_gt R 2 with hr|hr
  · obtain ⟨k,hk⟩ := exists_nat_ge (2/R)
    have hb := bound k 2 hr ((div_le_iff₀ hR).mp hk)
    have hS : S 2 = univ := filter_eq_self.mpr (fun i _ => hd i)
    rw [hS] at hb
    linarith only [hb,show 0 ≤ n*R^2 by positivity]
  have hb := sum_le_card_nsmul univ f (2*R) (fun i _ => hs i)
  rw [nsmul_eq_mul,card_univ,Fintype.card_fin] at hb
  refine hb.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hr.le (show 0 ≤ n*R by positivity),
    show 0 ≤ n*R by positivity]

/-- A quadratic estimate on the sum of the second differences.
The displaced points may lie outside the square. -/
theorem potential_upper {n : ℕ} {x : Fin n → Plane} {t R : ℝ} {z w : Plane}
    (ht : 0 < t) (hn : 1/100 ≤ t*Real.sqrt n) (hR : t ≤ R)
    (hx : ∀ i, Inside (x i)) (hd : ∀ i j, i ≠ j → t ≤ ‖x i-x j‖)
    (hz : Inside z) (hw : ‖w‖ ≤ R) :
    U x (z+w)+U x (z-w) ≤ 2*U x z + 16000000*n*R^2 := by
  let f (i : Fin n) := ‖z+w-x i‖ + ‖z-w-x i‖ - 2*‖z-x i‖
  have hb (i : Fin n) : f i ≤ 2*R ∧ f i * ‖x i-z‖ ≤ R^2 := by
    unfold f
    rw [show z+w-x i = (z-x i)+w by abel,show z-w-x i = (z-x i)-w by abel,
      norm_sub_rev (x i) z]
    exact difference_bound hw
  have h := shell_sum (d := fun i => ‖x i-z‖) (f := f) (ht.trans_le hR)
    (fun i => diameter (hx i) hz) (fun _ hA => separated_ball ht hn (hR.trans hA) hx hd z)
    (fun i => (hb i).1) (fun i => (hb i).2)
  unfold f at h
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  unfold U
  linarith only [h]

end Separation.Square.Jump
