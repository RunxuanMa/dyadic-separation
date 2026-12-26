import Separation.JumpUniform
import Separation.JumpFill

/-! # A symmetric comparison by moving matched pairs of masses -/
noncomputable section
namespace Separation.Square.JumpWeights
open Finset JumpEnergy
open scoped Classical
variable {ι : Type*} [Fintype ι] {X : ι → Plane} {w p : ι → ℝ} {a h R : ℝ}

private lemma energy_pos (X : ι → Plane) (hw : 0 ≤ w) : 0 ≤ energy X w :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hw i) (hw j)) (norm_nonneg _)

lemma potential_lip (hw : w ∈ feasible p a) (ha : a ≤ 1) (i j : ι)
    (hd : ‖X i-X j‖ ≤ R) : potential X w i ≤ potential X w j + R := by
  have hR := (norm_nonneg _).trans hd
  calc
    _ ≤ ∑ k, w k * (‖X j-X k‖+R) := sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (by linarith [norm_sub_le_norm_sub_add_norm_sub (X i) (X j) (X k)]) (hw.1.1 k)
    _ = potential X w j + a*R := by simp only [mul_add,sum_add_distrib,← sum_mul,hw.2,potential]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ha hR]

private lemma select_part {r : ι → ℝ} (hr : 0 ≤ r) (hh : 0 < h)
    (hs : h ≤ ∑ i, r i) :
    ∃ v : ι → ℝ, 0 ≤ v ∧ v ≤ r ∧ ∑ i, v i = h := by
  let t := h / ∑ i, r i
  have hp := hh.trans_le hs
  have ht : t ≤ 1 := (div_le_one hp).mpr hs
  have ht' : 0 < t := div_pos hh hp
  refine ⟨fun i => t*r i,fun i => mul_nonneg ht'.le (hr i),fun i => mul_le_of_le_one_left (hr i) ht,?_⟩
  rw [← mul_sum]
  exact div_mul_cancel₀ _ hp.ne'

theorem paired_energy (hw : w ∈ feasible p a) (ha : a ≤ 1)
    (hh : 0 < h) (e : Equiv.Perm ι)
    (hd : ∀ i, ‖X (e i)-X i‖ ≤ R)
    (hs : h ≤ ∑ i, min (w i) (p (e i)-w (e i))) :
    2*energy X w ≤ optimum X p (a-h)+optimum X p (a+h)+2*h*R := by
  obtain ⟨v,hv,hv',hs'⟩ := select_part (r := fun i => min (w i) (p (e i)-w (e i))) (fun i => le_min (hw.1.1 i)
    (sub_nonneg.mpr (hw.1.2 (e i)))) hh hs
  let u : ι → ℝ := fun j => v (e.symm j)
  have hu (j) : 0 ≤ u j := hv _
  have hs₁ : w+(-v) ∈ feasible p (a-h) := by
    have h₁ (i) : v i ≤ w i := (hv' i).trans (min_le_left _ _)
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,?_⟩
    · change 0 ≤ w i + -v i
      linarith [h₁ i]
    · change w i + -v i ≤ p i
      exact (add_le_of_nonpos_right (neg_nonpos.mpr (hv i))).trans (hw.1.2 i)
    · simp only [Pi.add_apply,Pi.neg_apply,sum_add_distrib,sum_neg_distrib,hw.2,hs',sub_eq_add_neg]
  have hs₂ : w+u ∈ feasible p (a+h) := by
    refine ⟨⟨fun i => add_nonneg (hw.1.1 i) (hu i),fun i => ?_⟩,?_⟩
    · have h' := (hv' (e.symm i)).trans (min_le_right _ _)
      rw [e.apply_symm_apply] at h'
      exact (add_comm _ _).trans_le (le_sub_iff_add_le.mp h')
    simp only [u,Pi.add_apply,sum_add_distrib,e.symm.sum_comp,hw.2,hs']
  have h₁ := le_optimum X hs₁
  have h₂ := le_optimum X hs₂
  rw [energy_add] at h₁ h₂
  have he : energy X (-v) = energy X v := by simp [energy]
  rw [he] at h₁
  simp only [Pi.neg_apply,neg_mul,sum_neg_distrib] at h₁
  have hcost : ∑ i, v i * potential X w i ≤ ∑ j, u j * potential X w j + h*R := by
    rw [← Equiv.sum_comp e (fun j => u j * potential X w j),← hs',sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [show u (e i) = v i by simp [u],← mul_add]
    exact mul_le_mul_of_nonneg_left (potential_lip hw ha _ _ (by rw [norm_sub_rev];exact hd i)) (hv i)
  linarith only [hcost,h₁,h₂,energy_pos X hv,energy_pos X (show 0 ≤ u from hu)]

end Separation.Square.JumpWeights
