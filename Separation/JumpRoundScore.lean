import Separation.JumpRound
import Separation.JumpUniform

/-! # Binary selections, ordered scores and uniform capacities -/
noncomputable section
namespace Separation.Square.JumpWeights
open Geometry Distance JumpEnergy Finset
open scoped Classical
variable {ι : Type} [Fintype ι] {X : ι → Plane} {w : ι → ℝ} {n : ℕ}

private def mask (A : Finset ι) (i : ι) : ℝ := if i ∈ A then 1 else 0

private lemma mask_mass (A : Finset ι) : ∑ i, mask A i = (A.card:ℝ) := by
  simp [mask]

private lemma mask_energy (A : Finset ι) (X : ι → Plane) :
    energy X (mask A) = ∑ i ∈ A, ∑ j ∈ A, ‖X i-X j‖ := by
  rw [energy]
  apply Eq.trans (sum_subset (subset_univ A) ?_).symm
  · refine sum_congr rfl fun i hi => ?_
    apply Eq.trans (sum_subset (subset_univ A) ?_).symm
    · exact sum_congr rfl fun j hj => by simp [mask,hi,hj]
    · intro j _ hj
      simp [mask,hj]
  intro i _ hi
  simp [mask,hi]

lemma binary_score (X : ι → Plane) (hb : ∀ i, w i = 0 ∨ w i = 1)
    (hs : ∑ i, w i = (n:ℝ)) :
    ∃ f : Fin n → ι, Function.Injective f ∧
      energy X w = score (allPairs (Fin n)) (X ∘ f) := by
  let A := univ.filter fun k => w k = 1
  have hwa : w = mask A := by
    funext i
    rcases hb i with h|h <;> simp [mask,A,h]
  rw [hwa,mask_mass] at hs
  have ha : Fintype.card A = n := by rw [Fintype.card_coe];exact_mod_cast hs
  let e := (Fintype.equivFinOfCardEq ha).symm
  let f := fun i => (e i).val
  have reindex (g : ι → ℝ) : ∑ i ∈ A, g i = ∑ i, g (f i) :=
    (sum_coe_sort A g).symm.trans (e.sum_comp (fun j : A => g j.val)).symm
  refine ⟨f,fun _ _ h => e.injective (Subtype.ext h),?_⟩
  rw [hwa,mask_energy,score_all,reindex]
  exact sum_congr rfl fun i _ => reindex (fun j => ‖X (f i)-X j‖)

lemma score_binary (X : ι → Plane) {f : Fin n → ι} (hf : Function.Injective f) :
    ∃ w ∈ feasible 1 (n:ℝ), energy X w = score (allPairs (Fin n)) (X ∘ f) := by
  let A := univ.image f
  refine ⟨mask A,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro i
    simp only [Pi.zero_apply,mask]
    split <;> norm_num
  · intro i
    simp only [Pi.one_apply,mask]
    split <;> norm_num
  · rw [mask_mass,show A.card = n by simp [A,card_image_of_injective _ hf]]
  rw [mask_energy,score_all]
  unfold A
  rw [sum_image hf.injOn]
  exact sum_congr rfl fun i _ => sum_image hf.injOn

private lemma scale_energy (X : ι → Plane) (w : ι → ℝ) (r : ℝ) :
    energy X (fun i => r*w i) = r^2 * energy X w := by
  simp only [energy,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

lemma normalized_upper (X : ι → Plane) (hcard : 0 < (Fintype.card ι:ℝ))
    (hw : w ∈ feasible 1 (n:ℝ)) :
    energy X w ≤ (Fintype.card ι:ℝ)^2 *
      optimum X (prob ι) ((n:ℝ)/Fintype.card ι) := by
  let k := (Fintype.card ι:ℝ)
  have hu : (fun i => k⁻¹*w i) ∈ feasible (prob ι) ((n:ℝ)/k) := by
    refine ⟨⟨fun i => mul_nonneg (inv_nonneg.mpr hcard.le) (hw.1.1 i),
      fun i => mul_le_of_le_one_right (inv_nonneg.mpr hcard.le) (hw.1.2 i)⟩,?_⟩
    rw [← mul_sum,hw.2,div_eq_inv_mul]
  have h := mul_le_mul_of_nonneg_left (le_optimum X hu) (sq_nonneg k)
  rw [scale_energy,← mul_assoc,← mul_pow,mul_inv_cancel₀ hcard.ne',one_pow,one_mul] at h
  exact h

lemma normalized_lower (hX : ∀ i, Inside (X i)) (hn : n ≤ Fintype.card ι)
    (hcard : 0 < (Fintype.card ι:ℝ)) :
    ∃ f : Fin n → ι, Function.Injective f ∧
      (Fintype.card ι:ℝ)^2 * optimum X (prob ι) ((n:ℝ)/Fintype.card ι)
        ≤ score (allPairs (Fin n)) (X ∘ f) + 2*(n:ℝ) := by
  let k := (Fintype.card ι:ℝ)
  have hsum : ∑ i, prob ι i = 1 := by
    simp only [prob,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hcard.ne']
  have ha : (n:ℝ)/k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hcard.le,(div_le_iff₀ hcard).mpr
      (by rw [one_mul]; exact_mod_cast hn)⟩
  obtain ⟨u,hu,he,_⟩ := exists_optimizer X (prob_nonneg ι) hsum ha
  have hw : (fun i => k*u i) ∈ feasible 1 (n:ℝ) := by
    refine ⟨⟨fun i => mul_nonneg hcard.le (hu.1.1 i),fun i => ?_⟩,?_⟩
    · exact (mul_le_mul_of_nonneg_left (hu.1.2 i) hcard.le).trans_eq (mul_inv_cancel₀ hcard.ne')
    rw [← mul_sum,hu.2,mul_div_cancel₀ _ hcard.ne']
  obtain ⟨v,hb,hs,hv⟩ := round_energy hX hw
  obtain ⟨f,hf,hf'⟩ := binary_score X hb hs
  rw [scale_energy,he,hf'] at hv
  exact ⟨f,hf,hv⟩

end Separation.Square.JumpWeights
