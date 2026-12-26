import Separation.JumpMass

/-! # Lower bound for combined slope width from the two inner secants

Each intermediate slope has a supporting point inside the open window.
The two secants may overlap, since only the larger tilted sample is used.
-/
noncomputable section
namespace Separation.Square.Jump
open Set
open scoped Classical

private lemma covered_width {n : ℕ} {A D l q R : ℝ} {W : Set ℝ}
    (hdiam : ∀ t ∈ W, ∀ p ∈ supports n A D t, ∀ q ∈ supports n A D t, p-q ≤ R)
    (hc : ∀ p ∈ Ioo l q, ∃ t ∈ W, p ∈ supports n A D t ∧ t ∈ breaks n) :
    q-l ≤ jumpWidth n A D W + turnWidth n A D W := by
  let E := eventsOn n W
  let T := (turn_finite n).toFinset.filter (· ∈ W)
  let site : ℝ ⊕ ℝ → ℝ := Sum.elim id id
  have hw (i : ℝ ⊕ ℝ) (hi : i ∈ E.disjSum T) : site i ∈ W := by
    cases i with
    | inl t => exact (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hi)).2
    | inr t => exact (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hi)).2
  change q-l ≤ ∑ t ∈ E, width n A D t + ∑ t ∈ T, width n A D t
  refine le_trans ?_ (Finset.sum_disjSum E T (fun i => width n A D (site i))).le
  refine closed_cover_length _ (fun i => sInf (supports n A D (site i)))
    (fun i => sSup (supports n A D (site i)))
    (fun i hi => sub_nonneg.mp (width_nonneg (hdiam _ (hw i hi)))) ?_
  intro p hp
  obtain ⟨t,ht,hs,hb⟩ := hc p hp
  have h := width_bounds (hdiam t ht) hs
  rcases hb with hE|hT
  · exact ⟨.inl t,Finset.inl_mem_disjSum.mpr (Finset.mem_filter.mpr
      ⟨(Finite.mem_toFinset (event_finite n)).mpr hE,ht⟩),h⟩
  exact ⟨.inr t,Finset.inr_mem_disjSum.mpr (Finset.mem_filter.mpr
    ⟨(Finite.mem_toFinset (turn_finite n)).mpr hT,ht⟩),h⟩

theorem inner_secants {n : ℕ} {A D u v r e R : ℝ}
    (hn : 2 ≤ n) (hA : 0 < A) (hD : Room n D) (hl : A ≤ u) (hr : v ≤ D)
    (hpos : 0 < r) (hgap : u+r < v) (he : 0 ≤ e) (h : MidError (value n) A D e)
    (hdiam : ∀ t ∈ Ioo u v, ∀ p ∈ supports n A D t, ∀ q ∈ supports n A D t, p-q ≤ R) :
    value n (u+r)-value n u - (value n v-value n (v-r)) - 2*e ≤
      (jumpWidth n A D (Ioo u v) + turnWidth n A D (Ioo u v))*r := by
  rw [← div_le_iff₀ hpos,show
    (value n (u+r)-value n u - (value n v-value n (v-r)) - 2*e)/r =
      (value n (u+r)-value n u-e)/r - (value n v-value n (v-r)+e)/r by ring]
  refine covered_width hdiam fun p hp => ?_
  have hu := (lt_div_iff₀ hpos).mp hp.2
  have hv := (div_lt_iff₀ hpos).mp hp.1
  obtain ⟨m,hm,hu',hv'⟩ : ∃ m ∈ Ioo u v,
      value n u-p*u+e < value n m-p*m ∧ value n v-p*v+e < value n m-p*m := by
    rcases le_total (value n (v-r)-p*(v-r)) (value n (u+r)-p*(u+r)) with h'|h'
    · exact ⟨u+r,⟨by linarith,hgap⟩,by linarith only [hu],by linarith only [hv,h']⟩
    exact ⟨v-r,⟨by linarith,by linarith⟩,by linarith only [hu,h'],by linarith only [hv]⟩
  obtain ⟨t,ht,hs,hb⟩ := tilt_cover (p := p) hn hA hD hl hm.1 hm.2 hr he h
    ((div_lt_iff₀ (sub_pos.mpr hm.2)).mpr (by linarith only [hv']))
    ((lt_div_iff₀ (sub_pos.mpr hm.1)).mpr (by linarith only [hu']))
  exact ⟨t,ht,hs,hb.imp_right And.left⟩

end Separation.Square.Jump
