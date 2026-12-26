import Separation.JumpEnergyBase

/-! # Finite rotation averaging

A finite sum of bounded differences along commuting maps cannot be uniformly
positive. Apply this to complex rotations to pass an upper bound on signed
linear combinations of rotated Manhattan lengths to the Euclidean lengths.
No probability measure on the circle is needed.
-/

noncomputable section
namespace Separation.Square.JumpEnergy
open Finset
open scoped Classical

/-- Sum over a long orbit for one map. Its term telescopes to a bounded
difference and the remaining terms keep their form by commutation. -/
private theorem shift_bound {α ι : Type*} [Nonempty α] (s : Finset ι)
    (T : ι → α → α) (hc : ∀ i j, Function.Commute (T i) (T j))
    (f : ι → α → ℝ) (B : ι → ℝ) (hb : ∀ i x, |f i x| ≤ B i)
    (δ : ℝ) (hδ : ∀ x, δ ≤ ∑ i ∈ s, (f i x - f i (T i x))) : δ ≤ 0 := by
  induction s using Finset.induction_on generalizing f B δ with
  | empty => simpa using hδ (Classical.arbitrary α)
  | @insert i s hi ih =>
    by_contra! hd
    obtain ⟨n,hn⟩ := exists_nat_gt (2*B i/δ)
    let g (j : ι) (x : α) := ∑ k ∈ range n, f j ((T i)^[k] x)
    have hg (j : ι) (x : α) : |g j x| ≤ n*B j := by
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_sum (s := range n)
        (fun k _ => hb j ((T i)^[k] x))
    have hs (x : α) : n*δ - 2*B i ≤ ∑ j ∈ s, (g j x - g j (T j x)) := by
      have H := sum_le_sum (s := range n) (fun k _ => hδ ((T i)^[k] x))
      rw [sum_const, card_range, nsmul_eq_mul, sum_comm, sum_insert hi] at H
      have H1 : ∑ k ∈ range n, (f i ((T i)^[k] x) - f i (T i ((T i)^[k] x))) =
          f i x - f i ((T i)^[n] x) := by
        simpa only [Function.iterate_succ_apply', Function.iterate_zero_apply] using
          sum_range_sub' (fun k => f i ((T i)^[k] x)) n
      have H2 (j : ι) :
          ∑ k ∈ range n, (f j ((T i)^[k] x) - f j (T j ((T i)^[k] x))) =
            g j x - g j (T j x) := by
        unfold g
        rw [sum_sub_distrib]
        exact congrArg (_ - ·) (sum_congr rfl
          (fun k _ => congrArg (f j) ((hc j i).iterate_right k x)))
      rw [H1, sum_congr (s₁ := s) rfl (fun j _ => H2 j)] at H
      linarith only [H, (abs_le.mp (hb i x)).2, (abs_le.mp (hb i ((T i)^[n] x))).1]
    exact (not_le.mpr (sub_pos.mpr ((div_lt_iff₀ hd).mp hn))) (ih g _ hg _ hs)

private abbrev UnitVec := {u : ℂ // ‖u‖ = 1}
private instance : Nonempty UnitVec := ⟨⟨1, norm_one⟩⟩

private def taxicab (v : ℂ) := |v.re| + |v.im|

private lemma unit_factor (v : ℂ) : ∃ z : UnitVec, v = (‖v‖ : ℂ) * z.val := by
  by_cases h : v = 0
  · exact ⟨⟨1, norm_one⟩, by simp [h]⟩
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr h
  refine ⟨⟨v/(‖v‖ : ℂ), ?_⟩, ?_⟩
  · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), div_self hn]
  · exact (mul_div_cancel₀ v (Complex.ofReal_ne_zero.mpr hn)).symm

private lemma factor_axis (u v : ℂ) (z : UnitVec) (hv : v = (‖v‖ : ℂ)*z.val) :
    taxicab (u * v) = ‖v‖ * taxicab (u * z.val) := by
  rw [show u*v = (‖v‖ : ℂ)*(u*z.val) by rw [← mul_assoc, mul_comm (‖v‖ : ℂ), mul_assoc, ← hv]]
  simp only [taxicab, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero, abs_mul, abs_of_nonneg (norm_nonneg _)]
  exact (mul_add _ _ _).symm

/-- If an upper bound is valid for the sum of both coordinate projections in
every orientation, it is valid for the Euclidean norm itself. -/
theorem rotation_bound {ι : Type*} [Fintype ι] (c : ι → ℝ) (v : ι → ℂ) {L : ℝ}
    (hl : 0 ≤ L)
    (h : ∀ u : ℂ, ‖u‖ = 1 →
      ∑ i, c i * (|(u * v i).re| + |(u * v i).im|) ≤ L) :
    ∑ i, c i * ‖v i‖ ≤ L := by
  choose z hz using fun i => unit_factor (v i)
  let T (i : ι) (u : UnitVec) : UnitVec :=
    ⟨u.val * (z i).val, by rw [norm_mul, u.property, (z i).property, mul_one]⟩
  have hc (i j : ι) : Function.Commute (T i) (T j) := by
    intro u
    apply Subtype.ext
    exact mul_right_comm _ _ _
  let f (i : ι) (u : UnitVec) := (c i * ‖v i‖) * taxicab u.val
  have hb (i : ι) (u : UnitVec) : |f i u| ≤ |c i * ‖v i‖| * 2 := by
    unfold f
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [abs_of_nonneg (show 0 ≤ taxicab u.val by unfold taxicab; positivity)]
    unfold taxicab
    linarith only [Complex.abs_re_le_norm u.val, Complex.abs_im_le_norm u.val, u.property]
  by_contra! H
  let S := ∑ i, c i * ‖v i‖
  have hS : 0 < S := hl.trans_lt H
  apply (sub_pos.mpr H).not_ge
  refine shift_bound univ T hc f _ hb (S-L) ?_
  intro u
  rw [sum_sub_distrib]
  apply sub_le_sub
  · have hp : 1 ≤ taxicab u.val :=
      u.property.ge.trans (Complex.norm_le_abs_re_add_abs_im u.val)
    change S ≤ ∑ i, c i * ‖v i‖ * taxicab u.val
    rw [← sum_mul]
    exact le_mul_of_one_le_right hS.le hp
  · refine le_trans ?_ (h u.val u.property)
    apply le_of_eq
    refine sum_congr rfl (fun i _ => ?_)
    change c i * ‖v i‖ * taxicab (u.val * (z i).val) = c i * taxicab (u.val * v i)
    rw [factor_axis _ _ _ (hz i), mul_assoc]

end Separation.Square.JumpEnergy
