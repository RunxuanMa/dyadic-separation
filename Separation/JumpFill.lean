import Separation.JumpWeightsBase

/-! # Filling a finite capacity constraint

The unnormalized value increases with mass, by filling towards the capacities.
The normalized value decreases, by rescaling a heavier optimizer. The two
comparisons give a relative mass error estimate uniformly in the site set.
-/
noncomputable section
namespace Separation.Square.JumpWeights
open JumpEnergy Finset
variable {ι : Type*} [Fintype ι] {X : ι → Plane} {p : ι → ℝ} {a b t : ℝ}

lemma optimum_le_square (hp : 0 ≤ p) (hs : ∑ i, p i = 1)
    (hx : ∀ i, Inside (X i)) (hb : b ∈ Set.Icc (0:ℝ) 1) :
    optimum X p b ≤ 2*b^2 := by
  obtain ⟨w,hw,he,_⟩ := exists_optimizer X hp hs hb
  calc
    _ = energy X w := he.symm
    _ ≤ ∑ i, ∑ j, w i * w j * 2 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (diameter (hx i) (hx j)) (mul_nonneg (hw.1.1 i) (hw.1.1 j))
    _ = _ := by simp only [← sum_mul,← mul_sum,hw.2];ring

lemma optimum_mono (X : ι → Plane) (hp : 0 ≤ p) (hs : ∑ i, p i = 1)
    (hb : 0 ≤ b) (hba : b ≤ a) (ha : a ≤ 1) :
    optimum X p b ≤ optimum X p a := by
  rcases hba.eq_or_lt with e | h
  · exact e ▸ le_rfl
  obtain ⟨w,hw,he,_⟩ := exists_optimizer X hp hs ⟨hb,hba.trans ha⟩
  let s := (a-b)/(1-b)
  have hden : 0 < 1-b := sub_pos.mpr (h.trans_le ha)
  have hs₀ : 0 ≤ s := div_nonneg (sub_nonneg.mpr hba) hden.le
  have hs₁ : s ≤ 1 := (div_le_iff₀ hden).mpr (by linarith)
  have hm : (1-s)*b+s*1 = a := by
    have hh : s*(1-b) = a-b := div_mul_cancel₀ _ hden.ne'
    linarith
  have hu := convex_mix hw (show p ∈ feasible p 1 from ⟨⟨hp,le_rfl⟩,hs⟩)
    (sub_nonneg.mpr hs₁) hs₀ (sub_add_cancel _ _)
  rw [hm] at hu
  have hl (i) : w i ≤ (1-s)*w i + s*p i := by
    linarith only [mul_le_mul_of_nonneg_left (hw.1.2 i) hs₀]
  rw [← he]
  refine le_trans ?_ (le_optimum X hu)
  apply sum_le_sum
  intro i _
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (mul_le_mul (hl i) (hl j) (hw.1.1 j) (hu.1.1 i)) (norm_nonneg _)

lemma normalized_antitone (X : ι → Plane) (hp : 0 ≤ p) (hs : ∑ i, p i = 1)
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1) :
    optimum X p a / a^2 ≤ optimum X p b / b^2 := by
  have ha₀ := hb.trans_le hba
  obtain ⟨w,hw,he,_⟩ := exists_optimizer X hp hs ⟨ha₀.le,ha⟩
  have hu : (fun i => b/a*w i) ∈ feasible p b := by
    refine ⟨⟨fun i => mul_nonneg (by positivity) (hw.1.1 i),fun i => ?_⟩,?_⟩
    · exact (mul_le_of_le_one_left (hw.1.1 i) ((div_le_one ha₀).mpr hba)).trans (hw.1.2 i)
    rw [← mul_sum,hw.2,div_mul_cancel₀ _ ha₀.ne']
  apply (le_div_iff₀ (sq_pos_of_pos hb)).mpr
  refine le_trans (le_of_eq ?_) (le_optimum X hu)
  rw [← he,show energy X w / a^2 * b^2 = (b/a)^2 * energy X w by ring]
  simp only [energy,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem fill_error (hp : 0 ≤ p) (hs : ∑ i, p i = 1) (hx : ∀ i, Inside (X i))
    (hb : 0 < b) (hba : b ≤ a) (ha : a ≤ 1) (ht : 0 < t) (ht' : t ≤ 1)
    (hrel : a ≤ b*(1+t)^2) :
    |optimum X p b / b^2 - optimum X p a / a^2| ≤ 30*t := by
  have ha₀ := hb.trans_le hba
  rw [abs_of_nonneg (sub_nonneg.mpr (normalized_antitone X hp hs hb hba ha))]
  have hl := div_le_div_of_nonneg_right (optimum_mono X hp hs hb.le hba ha) (sq_nonneg a)
  refine le_trans (sub_le_sub_left hl _) ?_
  have hdiff : a-b ≤ 3*t*a := by
    have h : (1+t)^2 ≤ 1+3*t := by nlinarith
    linarith only [hrel,mul_le_mul_of_nonneg_left h hb.le,
      mul_le_mul_of_nonneg_left hba ht.le]
  have hsquare : 0 ≤ a^2-b^2 := by nlinarith
  have hsq : a^2-b^2 ≤ 6*t*a^2 := by
    have h := mul_le_mul hdiff (show a+b ≤ 2*a by linarith) (by positivity) (by positivity)
    linarith only [h]
  have hu := optimum_le_square hp hs hx ⟨hb.le,hba.trans ha⟩
  calc
    _ = (optimum X p b / b^2) * ((a^2-b^2)/a^2) := by field_simp
    _ ≤ 2 * (6*t) := mul_le_mul ((div_le_iff₀ (by positivity)).mpr hu)
      ((div_le_iff₀ (by positivity)).mpr hsq) (div_nonneg hsquare (sq_nonneg a)) (by norm_num)
    _ ≤ _ := by linarith

end Separation.Square.JumpWeights
