import Separation.LocalDimension
import Separation.Obstruction

/-! # A common positive spacing margin for all surviving components -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}


omit [FiniteDimensional ℝ E] [Fintype V] [Fintype F] in
lemma closed_piece (hx : x ∈ Level n b s 0) : IsClosed (piece n b s x) :=
  isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx))
    (closure_minimal (connectedComponentIn_subset _ _) (isClosed_level n b s 0)))

omit [FiniteDimensional ℝ E] [Fintype V] [Fintype F] in
lemma piece_peak (H : PairList T) (hx : x ∈ Level n b s 0)
    (hc : IsCompact (Level (V := V) n b s 0)) :
    ∃ y ∈ piece n b s x, ∃ t : ℝ, RealFeas n b t y 0 ∧
      ∀ z ∈ piece n b s x, ∀ r, RealFeas n b r z 0 → r ≤ t := by
  let δ (y : V → E) := T.inf' H.existsPair fun e => ‖y e.1 - y e.2‖ ^ 2
  have hd : Continuous δ := by
    have h := Continuous.finset_inf' (f := fun e (y : V → E) => ‖y e.1 - y e.2‖ ^ 2)
      H.existsPair fun i _ => ((continuous_apply i.1).sub (continuous_apply i.2)).norm.pow 2
    convert h using 1
    funext y
    rw [Finset.inf'_apply]
  obtain ⟨y,hy,hm⟩ := (hc.of_isClosed_subset (closed_piece hx) (connectedComponentIn_subset _ _)
    ).exists_isMaxOn ⟨x,mem_connectedComponentIn hx⟩ hd.continuousOn
  refine ⟨y,hy,δ y,⟨fun i j hij => ?_,(connectedComponentIn_subset _ _ hy).2⟩,?_⟩
  · rw [add_zero]
    rcases H.covers i j hij with h|h
    · exact Finset.inf'_le _ h
    rw [norm_sub_rev]
    exact Finset.inf'_le _ h
  intro z hz r hr
  apply le_trans _ (hm hz)
  apply (Finset.le_inf'_iff _ _).mpr
  intro e he
  simpa using hr.1 _ _ (H.proper e he)

theorem peak_in_obstruction (H : PairList T) (hx : x ∈ Trace n b s)
    (hc : IsCompact (Level (V := V) n b s 0)) :
    ∃ t ∈ ObstructionLevels V n b, s < t ∧ ∃ y ∈ piece n b s x, RealFeas n b t y 0 := by
  obtain ⟨h0,hk⟩ := (mem_trace_iff x n b s).mp hx
  obtain ⟨y,hy,t,ht,hm⟩ := piece_peak H h0 hc
  have hst : s < t := by
    obtain ⟨z,hz,_,hv⟩ := minimal_rows (s := s) (n := n) (b := b) (x := x) h0 zero_lt_one
    have he : fixedSet n b s z = ∅ := (same_core h0 hz).1.trans hk
    have hp : ∀ᶠ r in 𝓝 s, RealFeas n b r z 0 := by
      refine Eventually.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
        (Eventually.of_forall fun _ => (connectedComponentIn_subset _ _ hz).2)
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h => (h hij).elim
      have hn : ‖z i-z j‖^2 ≠ s := by
        intro h
        have hi : i ∈ fixedSet n b s z := endpoints_of_minimal (fun v hw => (hv v hw).1)
          (j := j) ⟨hij,h⟩
        rw [he] at hi
        exact hi
      have hl : s < ‖z i-z j‖^2 := lt_of_le_of_ne (by
        simpa using (connectedComponentIn_subset _ _ hz).1 i j hij) hn.symm
      filter_upwards [gt_mem_nhds hl] with u hu _ using by simpa using (show u < _ from hu).le
    have hi : ∀ᶠ r : ℝ in 𝓝[>] s, s < r := self_mem_nhdsWithin
    obtain ⟨r,hr,hf⟩ := (hi.and (hp.filter_mono nhdsWithin_le_nhds)).exists
    exact hr.trans_le (hm z hz _ hf)
  have hn : NoGain y n b t := by
    obtain ⟨δ,hδ,hδ'⟩ := small_cone_piece (connectedComponentIn_subset _ _ hy)
    refine ⟨δ,hδ,fun v h hv hh hf => ?_⟩
    have hu : direction n b s y v := by
      refine ⟨fun e he => ?_,fun w hw => ?_⟩
      · obtain ⟨hij,heq⟩ := (mem_pairs _ _).mp he
        have hl := ht.1 _ _ hij
        linarith
      have he : ⟪n w.2,y w.1⟫ = b w.2 := (mem_walls _ _).mp hw
      have h' := hf.2 w.1 w.2
      rw [Pi.add_apply,inner_add_right,he] at h'
      rw [B_apply]
      linarith
    have hy' : y+v ∈ piece n b s x := by
      rw [piece,connectedComponentIn_eq hy]
      exact hδ' v hv hu
    exact (not_le.mpr (lt_add_of_pos_right t hh)) (hm _ hy' (t+h)
      ⟨fun i j hij => by simpa using hf.1 i j hij,hf.2⟩)
  refine ⟨t,⟨y,fun ho => ?_⟩,hst,y,hy,ht⟩
  have hd : depth (model y n) (active y n b t) = 0 := by
    by_contra h
    exact before_depth _ _ (Nat.pos_of_ne_zero h) (.inl ho)
  apply (no_gain_iff_core_nonempty y n b t ht).mp hn
  rw [← openStop_iff_core_empty,hd]
  exact ho


/-- Uniformity follows from the finite obstruction spectrum, without any
bound on the number of connected components. Here h is a squared increment. -/
theorem uniform_survival (H : PairList T) (hc : IsCompact (Level (V := V) n b s 0)) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ x ∈ Level (V := V) n b s 0,
      ((piece n b s x ∩ Level n b s h).Nonempty ↔ fixedSet n b s x = ∅) := by
  have ht : Tendsto (fun r : ℝ => s+r) (𝓝[>] 0) (𝓝 s) := by
    have hl : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hl.const_add s
  have hm : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t ∈ ObstructionLevels V n b, s < t → s+r < t := by
    apply (finite_obstruction_levels (V := V) n b).eventually_all.mpr
    intro t _
    by_cases h : s < t
    · exact (ht.eventually_lt_const h).mono fun _ a _ => a
    exact Eventually.of_forall fun _ a => (h a).elim
  filter_upwards [self_mem_nhdsWithin,hm] with h hh he x hx
  constructor
  · rintro ⟨y,hy,hf⟩
    exact (same_core hx hy).1.symm.trans ((mem_trace_iff y n b s).mp
      (mem_trace_of_positive y n b s hh hf)).2
  intro h0
  obtain ⟨t,ht',hl,y,hy,hf⟩ := peak_in_obstruction H ((mem_trace_iff x n b s).mpr ⟨hx,h0⟩) hc
  exact ⟨y,hy,fun i j hij => by linarith [he t ht' hl,hf.1 i j hij],hf.2⟩

end Separation.Geometry
