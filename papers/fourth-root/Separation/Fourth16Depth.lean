import Separation.Fourth16Bridge

/-! # The two concrete motions and the exact stopping index -/
noncomputable section
namespace Separation.Fourth
open Deletion Geometry
open scoped RealInnerProductSpace
variable {n : ℕ} {D : Table n}

lemma Checked.edge_motion (h : Checked D) {i j : Fin n}
    (he : (start D).graph.Adj i j) :
    0 ≤ row (M D) (move D.u) i j ∧
      (move D.u i = move D.u j →
        0 ≤ row (M D) (move D.v) i j ∧ move D.v i ≠ move D.v j) := by
  have hg := (h.edge_iff i j).mp he
  simp only [raw,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hg
  have hp := contacts h.contact i j
  simp only [contactCheck,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at hp
  have hnp : ¬ pos (gap (D.P i) (D.P j)) := by rw [hg.2]; decide
  obtain ⟨hu,hv⟩ := ((hp.resolve_left hg.1).2.resolve_left hnp)
  constructor
  · have hu' := nn_sound hu
    rw [← calc_move,calc_edge_row h] at hu'
    exact nonneg_of_mul_nonneg_right hu' h.side_pos
  intro eq
  obtain ⟨hv',hne⟩ := hv.resolve_left (fun e => pairApart_sound e eq)
  have hval := nn_sound hv'
  rw [← calc_move,calc_edge_row h] at hval
  exact ⟨nonneg_of_mul_nonneg_right hval h.side_pos,pairApart_sound hne⟩

lemma Checked.wall_motion (h : Checked D) {i : Fin n} {f : Face}
    (he : (start D).walls i f) :
    0 ≤ (M D).wall f (move D.u i) ∧
      ((M D).wall f (move D.u i) = 0 → 0 ≤ (M D).wall f (move D.v i)) := by
  have hg := (h.wall_iff i f).mp he
  simp only [raw,beq_iff_eq] at hg
  have hp := sides h.wall i f
  simp only [sideCheck,Bool.and_eq_true,Bool.or_eq_true] at hp
  have hnp : ¬ pos (wallGap D.L (D.P i) f) := by rw [hg]; decide
  obtain ⟨hu,hv⟩ := hp.2.resolve_left hnp
  have hu' := nn_sound hu
  rw [val_wallDir] at hu'
  refine ⟨hu',fun eq => ?_⟩
  have hnp' : ¬ pos (wallDir (D.u i) f) := by
    intro e
    have hpos := pos_sound e
    rw [val_wallDir] at hpos
    exact hpos.ne' eq
  have hv' := nn_sound (hv.resolve_left hnp')
  rw [val_wallDir] at hv'
  exact hv'

lemma Checked.first_motion (h : Checked D) : Admissible (M D) (start D) (move D.u) :=
  ⟨fun _ _ he => (h.edge_motion he).1,fun _ _ he => (h.wall_motion he).1⟩

lemma Checked.second_motion (h : Checked D) : Admissible (M D) (nextState D) (move D.v) :=
  ⟨fun _ _ he => ((h.edge_motion he.1).2 (he.2 _ h.first_motion)).1,
   fun _ _ he => (h.wall_motion he.1).2 (he.2 _ h.first_motion)⟩

lemma Checked.empty_after_two (h : Checked D) (i j : Fin n) :
    ¬ (iterate (M D) (start D) 2).graph.Adj i j := by
  intro he
  have h1 := he.1
  exact ((h.edge_motion h1.1).2 (h1.2 _ h.first_motion)).2 (he.2 _ h.second_motion)

lemma Checked.first_not_terminal (h : Checked D) : ¬ Terminal (M D) (start D) := by
  have hs := h.support
  simp only [sourceCheck,Bool.and_eq_true] at hs
  rintro (ho|hl)
  · have he := h.forced1.1
    exact ho _ _ he.1 (retained_forced _ _ he.2)
  exact pairApart_sound hs.1.2
    (hl _ _ ((h.edge_iff _ _).mpr hs.1.1.2) _ h.first_motion)

lemma Checked.second_not_terminal (h : Checked D) : ¬ Terminal (M D) (nextState D) := by
  obtain ⟨he,hf⟩ := h.forced1
  rintro (ho|hl)
  · exact ho _ _ he hf
  exact h.empty_after_two _ _ ⟨he,hl _ _ he⟩

theorem Checked.depth_two (h : Checked D) : depth (M D) (start D) = 2 := by
  have ht := terminal_depth (M D) (start D)
  have hle : depth (M D) (start D) ≤ 2 := by
    by_contra! hgt
    exact before_depth _ _ hgt (.inl (fun i j he => (h.empty_after_two i j he).elim))
  have h0 : depth (M D) (start D) ≠ 0 := by
    intro e
    rw [e] at ht
    exact h.first_not_terminal ht
  have h1 : depth (M D) (start D) ≠ 1 := by
    intro e
    rw [e] at ht
    exact h.second_not_terminal ht
  omega

theorem Checked.core_empty (h : Checked D) : core (M D) (start D) = ∅ := by
  apply (openStop_iff_core_empty _ _).mp
  rw [h.depth_two]
  exact fun i j he => (h.empty_after_two i j he).elim

theorem Checked.fourth_order (h : Checked D) :
    RealExactOrder (position D) inward offset (level D) 2 := by
  have he : (pairs (start D)).Nonempty :=
    ⟨(D.stay.1,D.stay.2), (mem_pairs _ _).mpr h.forced1.1.1⟩
  have ht := real_exact_order (position D) inward offset (level D)
    h.feasible he h.core_empty
  rw [show depth (model (position D) inward) (active (position D) inward offset (level D)) =
    2 from h.depth_two] at ht
  exact ht

end Separation.Fourth
end
