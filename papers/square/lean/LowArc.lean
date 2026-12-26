import Feedback

/-! The local effect of the four-window contraction on each plateau. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {E M : ℝ} {v : ℤ → ℝ}

lemma WellSpaced.fit (h : WellSpaced s) {i l : ℤ} (he : s.q i = s.q l) :
    l ≤ i+P j := by
  have hl := s.loc l
  have hi := s.loc i
  rw [he] at hi
  have hg := h.gap (s.q l-1)
  rw [sub_add_cancel] at hg
  have := h.wid; have := h.len; omega

lemma Feedback.drop (hr : Feedback p f s v E) (hw : WellSpaced s) (b : ℝ)
    {i l : ℤ} (hi : i ≤ l) (he : s.q i = s.q l) :
    remMass p f b s i - remMass p f b s l ≤ E := by
  rcases hi.eq_or_lt with h|h
  · rw [h,sub_self]; exact hr.nonneg
  have hh := hr.floor i (l-i) (by omega) (by linarith [hw.fit he])
  rw [← prim_diff p f i (by omega),add_sub_cancel] at hh
  unfold remMass; rw [he]; linarith

lemma Feedback.trunc_drop (hr : Feedback p f s (truncRem p f b s M) E) (hw : WellSpaced s)
    {i l : ℤ} (hi : i ≤ l) (he : s.q i = s.q l) :
    truncRem p f b s M i - truncRem p f b s M l ≤ E :=
  clip_diff M hr.nonneg (hr.drop hw b hi he)

lemma WellSpaced.local_sample (hw : WellSpaced s) (hv : Cyclic (P j) v) (he : 0 ≤ E)
    (hl : phaseMass j (upLow s v) ≤ 2*E*P j) (m : ℤ) :
    ∃ i, m ≤ i ∧ i < m+margin j ∧ quad j (upLow s v) i ≤ 100000*E := by
  have ha := hw.many
  have hb := hw.len
  have hm : 0 < margin j := by unfold margin; omega
  have hh := segment_dom (quad_per (upLow_per s hv)) (quad_nn _ _) m
    (show margin j ≤ P j by unfold margin; omega)
  rw [quad_sum (upLow_per s hv)] at hh
  have hc : 8*(P j:ℝ) ≤ 100000*margin j := by
    exact_mod_cast (show 8*P j ≤ 100000*margin j by unfold margin; omega)
  have h₁ : 4*phaseMass j (upLow s v) ≤ ∑ _ ∈ residues (margin j), 100000*E := by
    rw [sum_const,nsmul_eq_mul,res_card hm]
    linarith [mul_le_mul_of_nonneg_right hc he]
  obtain ⟨l,ht,hu⟩ := exists_le_of_sum_le ⟨_,res_emod hm 0⟩ (hh.trans h₁)
  rw [mem_res] at ht
  exact ⟨m+l,by omega,by omega,hu⟩

lemma WellSpaced.local_arc (hw : WellSpaced s) {x y : ℤ}
    (hx : Interior s (tick j) x) (hy : Interior s (tick j) y)
    (he : s.q x = s.q y) (hd : y-x ≤ 80*tick j) :
    ∃ m, ∀ i, m ≤ i → i < m+margin j →
      i ≤ x ∧ y ≤ i+overhang j ∧ s.q i = s.q x ∧ s.q (i+overhang j) = s.q y ∧ OpenArc s i := by
  unfold Interior at hx hy
  rw [he] at hx
  have hl := hw.gap (s.q y-1)
  rw [sub_add_cancel] at hl
  have ht := hw.many; have ho := hw.over
  refine ⟨max (s.cut (s.q y-1)+2*margin j) (y-overhang j),?_⟩
  intro i h₁ h₂
  have ha : s.cut (s.q y-1) < i-margin j ∧ i+overhang j+margin j ≤ s.cut (s.q y) ∧
      i ≤ x ∧ y ≤ i+overhang j := by
    unfold margin at *
    rw [max_def] at h₁ h₂; split_ifs at h₁ h₂ <;> omega
  have hm : 0 < margin j := by unfold margin; omega
  refine ⟨ha.2.2.1,ha.2.2.2,he ▸ ?_,s.on_level (by omega) (by omega),?_⟩
  · exact s.on_level (by omega) (by omega)
  unfold OpenArc
  rw [s.on_level (n := s.q y) (i := i+overhang j+margin j) (by omega) ha.2.1,
    s.on_level ha.1 (by omega)]

end Separation.Square.InfiniteJumps.Grid
