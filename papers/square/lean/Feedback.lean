import ArcCount

/-! Four overlapping windows contract the total clipped increase on low windows. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

variable {v : ℤ → ℝ} {E M : ℝ}

structure Feedback (p : Params j) (f : ℤ → ℝ) (s : Stairs j) (v : ℤ → ℝ) (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  floor : ∀ i l, 0 < l → l ≤ P j → -E ≤ segment i l (density p f)
  extra : ∀ i, 9*phaseMass j (upLow s v) ≤
    (P j:ℝ)*(segment i (overhang j) (density p f)+E)

lemma Scale.exact_core (h : Scale p B f b s D) (hm : D ≤ M) {i : ℤ}
    (hi : Interior s (tick j) i) : truncRem p f b s M i = remMass p f b s i :=
  clip_same ((h.control.2 i hi).trans hm)

lemma Scale.feedback_point (h : Scale p B f b s D) (hm : D ≤ M)
    (hr : Feedback p f s (truncRem p f b s M) E) (i : ℤ) :
    let g := upLow s (truncRem p f b s M)
    9*phaseMass j g ≤ 9*phaseMass j g * crossingCount s i + (P j:ℝ)*(quad j g i+E) := by
  intro g
  have hp := real_period j
  have hn : 0 ≤ phaseMass j g := sum_nonneg fun _ _ => upLow_nn _ _ _
  by_cases hi : crossingCount s i < 1
  · obtain ⟨ho,hl,hu,he⟩ := h.spaced.arc_of_cross hi
    have hh := h.quad_le (h.trunc_per M) ho
    rw [h.exact_core hm hl,h.exact_core hm hu,remMass,remMass,he,
      sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,prim_diff p f i h.spaced.over.2.2.1] at hh
    apply (hr.extra i).trans
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (h.spaced.cross_nn i))
    exact mul_le_mul_of_nonneg_left (add_le_add hh le_rfl) hp.le
  apply le_add_of_le_of_nonneg
  · exact le_mul_of_one_le_right (by positivity) (le_of_not_gt hi)
  exact mul_nonneg hp.le (add_nonneg (quad_nn _ _ _) hr.nonneg)

theorem Scale.low_contract (h : Scale p B f b s D) (hm : D ≤ M)
    (hr : Feedback p f s (truncRem p f b s M) E) :
    phaseMass j (upLow s (truncRem p f b s M)) ≤ 2*E*P j := by
  let g := upLow s (truncRem p f b s M)
  have hp := real_period j
  have hn : 0 ≤ phaseMass j g := sum_nonneg fun _ _ => upLow_nn _ _ _
  have hs := sum_le_sum (s := residues (P j)) (fun i _ => h.feedback_point hm hr i)
  change ∑ _ ∈ residues (P j), 9*phaseMass j g ≤ ∑ i ∈ residues (P j),
    (9*phaseMass j g * crossingCount s i + (P j:ℝ)*(quad j g i+E)) at hs
  rw [sum_const,sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,res_card (p_pos j)] at hs
  have ht : ∑ i ∈ residues (P j), quad j g i = 4*phaseMass j g :=
    quad_sum (upLow_per s (h.trunc_per M))
  have hw := mul_le_mul_of_nonneg_left h.spaced.cross_mass hn
  unfold phaseMass at hw ht hs hn ⊢
  change ∑ i ∈ residues (P j), g i ≤ 2*E*P j
  rw [ht] at hs
  apply le_of_mul_le_mul_left _ hp
  linarith

end Separation.Square.InfiniteJumps.Grid
