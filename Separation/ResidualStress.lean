import Separation.Stress
import Separation.EnvelopeFormula

/-! # Characterizing each winning depth by stresses on the residual rows -/
noncomputable section
namespace Separation.Geometry
open Deletion Filter Topology Set Distance Contact
open scoped RealInnerProductSpace Classical
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

def residual (x : V → E) (n : F → E) (b : F → ℝ) (s : ℝ) (j : ℕ) :=
  iterate (model x n) (active x n b s) j

def carries (x : V → E) (n : F → E) (b : F → ℝ) (s : ℝ) (j : ℕ) :=
  ∃ U ⊆ sites (residual x n b s j), Stress x n b s U

omit [FiniteDimensional ℝ E] in
lemma residual_subset (j : ℕ) :
    sites (residual x n b s j) ⊆ sites (active x n b s) := by
  induction j with
  | zero => exact Finset.Subset.refl _
  | succ j ih =>
    apply Finset.Subset.trans _ ih
    rintro (e|w) hi
    · have h := (mem_pairs _ _).mp (Finset.inl_mem_disjSum.mp hi)
      exact Finset.inl_mem_disjSum.mpr ((mem_pairs _ _).mpr h.1)
    have h := (mem_walls _ _).mp (Finset.inr_mem_disjSum.mp hi)
    exact Finset.inr_mem_disjSum.mpr ((mem_walls _ _).mpr h.1)

theorem residual_alternative (hi : StrictRoom n b) (j : ℕ) :
    carries x n b s j ↔ ¬ OpenStop (model x n) (residual x n b s j) := by
  let S := residual x n b s j
  constructor
  · rintro ⟨U,hU,h⟩ hop
    obtain ⟨v,hv,hgen⟩ := simultaneous (A x) (B n) (pairs S) (walls S) (pairs S) (A x)
    obtain ⟨c,hc,he⟩ := h.weights
    obtain ⟨e,hem⟩ := h.pair hi
    have hp := Finset.inl_mem_disjSum.mp (hU hem)
    have hpos : 0 < A x e v := lt_of_le_of_ne (hv.1 e hp) fun hz =>
      hop _ _ ((mem_pairs S e).mp hp) ((forced_iff x n S e).mp (hgen e hp hz.symm))
    apply (show 0 < ∑ i ∈ U, c i * rows x n i v from ?_).ne' (he v)
    refine Finset.sum_pos' ?_ ⟨.inl e,hem,mul_pos (hc _ hem) hpos⟩
    rintro (a|w) ha
    · exact mul_nonneg (hc _ ha).le (hv.1 a (Finset.inl_mem_disjSum.mp (hU ha)))
    exact mul_nonneg (hc _ ha).le (hv.2 w (Finset.inr_mem_disjSum.mp (hU ha)))
  intro h
  unfold OpenStop at h
  push_neg at h
  obtain ⟨a,c,hac,hf⟩ := h
  have hp : Sum.inl (a,c) ∈ sites S :=
    Finset.inl_mem_disjSum.mpr ((mem_pairs _ _).mpr hac)
  have hz : ∀ v, (∀ i ∈ sites S, 0 ≤ rows x n i v) → rows x n (.inl (a,c)) v = 0 :=
    fun v h => (forced_iff x n S (a,c)).mpr hf v
      ⟨fun _ he => h _ (Finset.inl_mem_disjSum.mpr he),
       fun _ hw => h _ (Finset.inr_mem_disjSum.mpr hw)⟩
  obtain ⟨U,hU,hn,_,hw⟩ := small_dependence (rows x n) (sites S) hp hz
  exact ⟨U,hU,⟨Finset.Subset.trans hU (residual_subset j),hn,hw⟩⟩

lemma carries_before (hi : StrictRoom n b) {j : ℕ} (hj : j < rounds n b s x) :
    carries x n b s j :=
  (residual_alternative hi j).mpr fun h => before_depth _ _ hj (.inl h)

lemma released_at_depth (hi : StrictRoom n b) (hx : x ∈ Winners T n b s) :
    ¬ carries x n b s (rounds n b s x) := by
  have ho := (openStop_iff_core_empty (model x n) _).mpr ((mem_trace_iff _ _ _ _).mp hx.1).2
  exact fun h => (residual_alternative hi _).mp h ho

theorem depth_by_stresses (hi : StrictRoom n b)
    (hc : IsCompact (Level (V := V) n b s 0))
    (hr : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b s x u) (k : ℕ) :
    bestDepth T n b s = k ↔
      (∀ x ∈ Winners T n b s, ∀ j < k, carries x n b s j) ∧
      ∃ x ∈ Winners T n b s, ¬ carries x n b s k := by
  obtain ⟨x,hx,he⟩ := min_rounds T n b s hc hr
  constructor
  · rintro rfl
    refine ⟨fun y hy j hj => carries_before hi (hj.trans_le ?_),x,hx,?_⟩
    · exact Nat.sInf_le (mem_image_of_mem _ hy)
    rw [← he]
    exact released_at_depth hi hx
  rintro ⟨h,⟨y,hy,hn⟩⟩
  have h1 : bestDepth T n b s ≤ rounds n b s y := Nat.sInf_le (mem_image_of_mem _ hy)
  exact le_antisymm (h1.trans (le_of_not_gt (fun h2 => hn (carries_before hi h2))))
    (le_of_not_gt fun h2 => (released_at_depth hi hx) (h x hx _ (he.trans_lt h2)))

theorem square_root_test (ht : PairList T) (hw : Wide n b) (hi : StrictRoom n b)
    (hs : 0 < s) (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hr : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u) :
    (∃ a : ℝ, 0 < a ∧ Tendsto (fun h => rightLoss T n b s h / Real.sqrt h)
      (𝓝[>] 0) (𝓝 a)) ↔
    (∀ x ∈ Winners T n b (s^2), ∃ U, Stress x n b (s^2) U) ∧
      ∃ x ∈ Winners T n b (s^2), ¬ carries x n b (s^2) 1 := by
  have hk : bestDepth T n b (s^2) = 1 ↔
      (∀ x ∈ Winners T n b (s^2), ∃ U, Stress x n b (s^2) U) ∧
      ∃ x ∈ Winners T n b (s^2), ¬ carries x n b (s^2) 1 := by
    rw [depth_by_stresses hi hc hr]
    apply and_congr_left'
    constructor
    · intro h x hx
      obtain ⟨U,_,hU⟩ := h x hx 0 zero_lt_one
      exact ⟨U,hU⟩
    intro h x hx j hj
    obtain ⟨U,hU⟩ := h x hx
    rw [show j = 0 by omega]
    exact ⟨U,hU.activeRows,hU⟩
  constructor
  · rintro ⟨a,ha,hl⟩
    simp_rw [Real.sqrt_eq_rpow] at hl
    have he := (leading_exponent ht hw hs hc hr ha.ne' hl).2.1
    apply hk.mp
    unfold exponent at he
    have h2 : (2:ℕ) = 2^bestDepth T n b (s^2) := by
      simp only [one_div,inv_inj] at he
      exact_mod_cast he
    exact (pow_right_strictMono₀ (show 1 < (2:ℕ) by decide)).injective (by rw [pow_one,← h2])
  intro h
  have hact (x) (hx : x ∈ Winners T n b (s^2)) : (pairs (active x n b (s^2))).Nonempty := by
    obtain ⟨U,hU⟩ := h.1 x hx
    obtain ⟨e,he⟩ := hU.pair hi
    exact ⟨e,Finset.inl_mem_disjSum.mp (hU.activeRows he)⟩
  obtain ⟨a,ha,_,hl⟩ := finiteCoefficient ht hw hs hc hr hact
  rw [hk.mpr h] at hl
  norm_num [exponent] at hl
  simp_rw [Real.sqrt_eq_rpow]
  exact ⟨_,by positivity,hl⟩

end Separation.Geometry
