import Separation.FourthGlobal

/-! Dimension of the span of undirected pair weights of positive stresses.
Wall loads are omitted. Reversing an oriented incidence contributes to
the same coordinate, so duplicated orientations cannot inflate the rank. -/
noncomputable section
namespace Separation.Geometry.Fourth
open Deletion Filter Topology Set Distance Contact
open scoped Classical
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

def pairLoad (U : Finset (Incidence V F)) (c : Incidence V F → ℝ) (e : V × V) : ℝ :=
  (if Sum.inl e ∈ U then c (.inl e) else 0) +
  (if Sum.inl e.swap ∈ U then c (.inl e.swap) else 0)

def loads (x : V → E) (n : F → E) (b : F → ℝ) (s : ℝ) (j : ℕ) : Set (V × V → ℝ) :=
  {f | ∃ U ⊆ sites (residual x n b s j), U.Nonempty ∧
    ∃ c : Incidence V F → ℝ, (∀ i ∈ U, 0 < c i) ∧
      (∀ v, ∑ i ∈ U, c i * rows x n i v = 0) ∧ f = pairLoad U c}

def loadRank (x : V → E) (n : F → E) (b : F → ℝ) (s : ℝ) (j : ℕ) : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (loads x n b s j))

omit [FiniteDimensional ℝ E] in
lemma nested (j : ℕ) : loads x n b s (j+1) ⊆ loads x n b s j := by
  rintro f ⟨U,hU,rest⟩
  refine ⟨U,?_,rest⟩
  rintro (e|w) hi
  · exact Finset.inl_mem_disjSum.mpr ((mem_pairs _ _).mpr
      ((mem_pairs _ _).mp (Finset.inl_mem_disjSum.mp (hU hi))).1)
  exact Finset.inr_mem_disjSum.mpr ((mem_walls _ _).mpr
    ((mem_walls _ _).mp (Finset.inr_mem_disjSum.mp (hU hi))).1)

omit [FiniteDimensional ℝ E] in
lemma zero_off {e : V × V} {j : ℕ} (he : Sum.inl e ∉ sites (residual x n b s j))
    {f} (hf : f ∈ Submodule.span ℝ (loads x n b s j)) : f e = 0 := by
  let ev : (V × V → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj e
  suffices Submodule.span ℝ (loads x n b s j) ≤ LinearMap.ker ev from
    LinearMap.mem_ker.mp (this hf)
  apply Submodule.span_le.mpr
  rintro _ ⟨U,hU,_,c,_,_,rfl⟩
  have h : Sum.inl e ∉ U := fun hh => he (hU hh)
  have hr : Sum.inl e.swap ∉ U := by
    intro hi
    exact he (Finset.inl_mem_disjSum.mpr ((mem_pairs _ _).mpr
      ((mem_pairs _ _).mp (Finset.inl_mem_disjSum.mp (hU hi))).symm))
  apply LinearMap.mem_ker.mpr
  change pairLoad U c e = 0
  simp only [pairLoad,if_neg h,if_neg hr,add_zero]

theorem drop (hx : x ∈ Trace n b s) {j : ℕ} (hj : j < rounds n b s x) :
    loadRank x n b s (j+1) < loadRank x n b s j := by
  obtain ⟨U,hU,hS,e,he,hn⟩ := lost_stress hx hj
  obtain ⟨c,hc,hz⟩ := hS.weights
  have ht : pairLoad U c ∈ loads x n b s j := ⟨U,hU,hS.nonempty,c,hc,hz,rfl⟩
  have hp : 0 < pairLoad U c e := by
    rw [pairLoad,if_pos he]
    apply add_pos_of_pos_of_nonneg (hc _ he)
    split
    · exact (hc _ (by assumption)).le
    exact le_rfl
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge (Submodule.span_mono (nested j)) fun h =>
    hp.ne' (zero_off hn (h (Submodule.subset_span ht)))

/-- A trace point of depth k needs at least k linearly independent
undirected pair load vectors, even if all wall weights are forgotten. -/
theorem depth_le_rank (hx : x ∈ Trace n b s) :
    rounds n b s x ≤ loadRank x n b s 0 := by
  have step (j : ℕ) (hj : j ≤ rounds n b s x) :
      j + loadRank x n b s j ≤ loadRank x n b s 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := ih (Nat.le_of_succ_le hj)
      have h2 := drop hx (Nat.lt_of_succ_le hj)
      omega
  exact le_trans (Nat.le_add_right _ _) (step _ le_rfl)

/-- Exponent restriction from just one right-trace winner. -/
theorem exponent_bound (ht : PairList T) (hw : Wide n b)
    (hs : 0 < s) (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hr : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u)
    (hx : x ∈ Winners T n b (s^2)) {p a : ℝ} (ha : a ≠ 0)
    (hl : Tendsto (fun h => rightLoss T n b s h / h ^ p) (𝓝[>] 0) (𝓝 a)) :
    exponent (loadRank x n b (s^2) 0) ≤ p := by
  rw [(leading_exponent ht hw hs hc hr ha hl).2.1]
  apply exp_anti
  exact (Nat.sInf_le (mem_image_of_mem (rounds n b (s^2)) hx)).trans (depth_le_rank hx.1)

theorem fourth_needs_two (ht : PairList T) (hw : Wide n b)
    (hs : 0 < s) (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hr : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u)
    (hx : x ∈ Winners T n b (s^2)) (h : FourthRoot T n b s) :
    2 ≤ loadRank x n b (s^2) 0 := by
  obtain ⟨a,ha,hl⟩ := h
  have hb := exponent_bound ht hw hs hc hr hx ha.ne' hl
  by_contra! hf
  have hh := (exp_anti (show loadRank x n b (s^2) 0 ≤ 1 by omega)).trans hb
  norm_num [exponent] at hh

end Separation.Geometry.Fourth
