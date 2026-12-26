import Separation.ResidualStress

/-! Fourth-root classification and a necessary nested-support obstruction.
The argument uses right-trace winners throughout, including at jumps. -/

noncomputable section
namespace Separation.Geometry
open Deletion Filter Topology Set Distance Contact
open scoped RealInnerProductSpace Classical
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

def FourthRoot (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Tendsto (fun h => rightLoss T n b s h / h ^ (1/4 : ℝ))
    (𝓝[>] 0) (𝓝 a)

omit [FiniteDimensional ℝ E] in
lemma carries_initial {j : ℕ} (h : carries x n b s j) : carries x n b s 0 := by
  obtain ⟨U,_,hU⟩ := h
  exact ⟨U,hU.activeRows,hU⟩

theorem fourth_root_test (ht : PairList T) (hw : Wide n b) (hi : StrictRoom n b)
    (hs : 0 < s) (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hr : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u) :
    FourthRoot T n b s ↔
      (∀ x ∈ Winners T n b (s^2), carries x n b (s^2) 1) ∧
      ∃ x ∈ Winners T n b (s^2), ¬ carries x n b (s^2) 2 := by
  have hk : bestDepth T n b (s^2) = 2 ↔
      (∀ x ∈ Winners T n b (s^2), carries x n b (s^2) 1) ∧
      ∃ x ∈ Winners T n b (s^2), ¬ carries x n b (s^2) 2 := by
    rw [depth_by_stresses hi hc hr]
    apply and_congr_left'
    constructor
    · exact fun h x hx => h x hx 1 (by decide)
    intro h x hx j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact carries_initial (h x hx)
    exact h x hx
  constructor
  · rintro ⟨a,ha,hl⟩
    have he := (leading_exponent ht hw hs hc hr ha.ne' hl).2.1
    apply hk.mp
    unfold exponent at he
    have h2 : (4:ℕ) = 2^bestDepth T n b (s^2) := by
      simp only [one_div,inv_inj] at he
      exact_mod_cast he
    exact (pow_right_strictMono₀ (show 1 < (2:ℕ) by decide)).injective h2.symm
  intro h
  have hact (x) (hx : x ∈ Winners T n b (s^2)) : (pairs (active x n b (s^2))).Nonempty := by
    obtain ⟨U,_,hU⟩ := h.1 x hx
    obtain ⟨e,he⟩ := hU.pair hi
    exact ⟨e,Finset.inl_mem_disjSum.mp (hU.activeRows he)⟩
  obtain ⟨a,ha,_,hl⟩ := finiteCoefficient ht hw hs hc hr hact
  rw [hk.mpr h] at hl
  norm_num [exponent] at hl
  exact ⟨_,by positivity,hl⟩

namespace Fourth

private lemma tilt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {v w : X} (r : X →L[ℝ] ℝ) (hv : 0 ≤ r v) (hw : r v = 0 → 0 ≤ r w) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ r (v + t • w) := by
  rcases hv.eq_or_lt with he|he
  · filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht
    rw [map_add,map_smul,smul_eq_mul]
    exact add_nonneg hv (mul_nonneg ht.le (hw he.symm))
  have hc : Continuous (fun t : ℝ => r (v + t • w)) :=
    r.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hp := (hc.tendsto 0).eventually_const_lt (show 0 < r (v + (0:ℝ) • w) by simpa using he)
  exact (hp.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le

omit [FiniteDimensional ℝ E] in
/-- If no forced contact is lost, deletion locks the new graph. -/
theorem locks {S : State V F}
    (h : ∀ i j, S.graph.Adj i j → Forced (model x n) S i j → Retained (model x n) S i j) :
    Locked (model x n) (step (model x n) S) := by
  let S' := step (model x n) S
  obtain ⟨v,hv,hp,hw⟩ := simultaneous_pairs (A x) (B n) (pairs S) (walls S) (A x)
  intro i j he w hw'
  have hW := (cone_iff x n S' w).mpr hw'
  have p : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e ∈ pairs S, 0 ≤ A x e (v + t • w) := by
    apply (eventually_all_finset _).mpr
    intro e he'
    apply tilt _ (hv.1 _ he')
    intro hz
    have hh := (forced_iff x n S e).mp (hp _ he' hz)
    have ha := (mem_pairs S _).mp he'
    exact hW.1 e ((mem_pairs S' _).mpr ⟨ha,h _ _ ha hh⟩)
  have q : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ f ∈ walls S, 0 ≤ B n f (v + t • w) := by
    apply (eventually_all_finset _).mpr
    intro f hf
    apply tilt _ (hv.2 _ hf)
    exact fun hz => hW.2 f ((wall_update x n S _).mpr ⟨hf,hw _ hf hz⟩)
  obtain ⟨t,ht,h1,h2⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    (p.and q)).exists
  have e1 := he.2 _ ((cone_iff x n S v).mp hv)
  have e2 := he.2 _ ((cone_iff x n S (v + t • w)).mp ⟨h1,h2⟩)
  simp only [Pi.add_apply,Pi.smul_apply,e1,add_right_inj] at e2
  exact smul_right_injective _ ht.ne' e2

theorem lost_edge (hx : x ∈ Trace n b s) {j : ℕ} (hj : j < rounds n b s x) :
    ∃ i k, (residual x n b s j).graph.Adj i k ∧
      Forced (model x n) (residual x n b s j) i k ∧
      ¬ (residual x n b s (j+1)).graph.Adj i k := by
  by_contra! hf
  have hh : Locked (model x n) (residual x n b s (j+1)) :=
    locks (fun i k he h => (hf i k he h).2)
  rcases (Nat.succ_le_of_lt hj).eq_or_lt with ht|ht
  · obtain ⟨i,k,he,he'⟩ := forced_before_depth (model x n) (active x n b s) hj
    have h1 := hf i k he he'
    have h2 := retained_forced _ _ (hh _ _ h1)
    have ho : OpenStop (model x n) (residual x n b s (rounds n b s x)) :=
      (openStop_iff_core_empty (model x n) _).mpr ((mem_trace_iff _ _ _ _).mp hx).2
    rw [← ht] at ho
    exact ho _ _ h1 h2
  exact before_depth _ _ ht (.inr hh)

private lemma supporting {I X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] (A : I → X →L[ℝ] ℝ) (S : Finset I) {j : I} (hj : j ∈ S)
    (hz : ∀ v, (∀ i ∈ S, 0 ≤ A i v) → A j v = 0) :
    ∃ U ⊆ S, j ∈ U ∧ ∃ c : I → ℝ, (∀ i ∈ U, 0 < c i) ∧
      ∀ v, ∑ i ∈ U, c i * A i v = 0 := by
  obtain ⟨w,hw,he⟩ := finite_dual (g := -A j) A S (fun v hv => by
    rw [ContinuousLinearMap.neg_apply,hz v hv,neg_zero])
  let f (i) := w i + if j = i then 1 else 0
  have hf (i) : 0 ≤ f i := add_nonneg (hw i) (by split <;> simp)
  have hf' : 0 < f j := by simpa [f] using add_pos_of_nonneg_of_pos (hw j) one_pos
  have hf0 (v) : ∑ i ∈ S, f i * A i v = 0 := by
    simp only [f,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
      if_pos hj,he,ContinuousLinearMap.neg_apply,neg_add_cancel]
  let P := S.filter fun i => 0 < f i
  refine ⟨P,Finset.filter_subset _ _,Finset.mem_filter.mpr ⟨hj,hf'⟩,f,
    fun _ hi => (Finset.mem_filter.mp hi).2,fun v => ?_⟩
  refine Eq.trans ?_ (hf0 v)
  exact Finset.sum_filter_of_ne fun i _ hn => lt_of_le_of_ne (hf i)
    (fun h => hn (by rw [← h,zero_mul]))

/-- Every nonterminal stage has a positive stress charging an edge
that is absent from all later stages. -/
theorem lost_stress (hx : x ∈ Trace n b s) {j : ℕ} (hj : j < rounds n b s x) :
    ∃ U ⊆ sites (residual x n b s j), Stress x n b s U ∧
      ∃ e, Sum.inl e ∈ U ∧ Sum.inl e ∉ sites (residual x n b s (j+1)) := by
  let S := residual x n b s j
  obtain ⟨a,c,hac,hf,hn⟩ := lost_edge hx hj
  have hp : Sum.inl (a,c) ∈ sites S :=
    Finset.inl_mem_disjSum.mpr ((mem_pairs _ _).mpr hac)
  have hz : ∀ v, (∀ i ∈ sites S, 0 ≤ rows x n i v) → rows x n (.inl (a,c)) v = 0 :=
    fun v h => (forced_iff x n S (a,c)).mpr hf v
      ⟨fun _ he => h _ (Finset.inl_mem_disjSum.mpr he),
       fun _ hw => h _ (Finset.inr_mem_disjSum.mpr hw)⟩
  obtain ⟨U,hU,hu,hw⟩ := supporting (rows x n) (sites S) hp hz
  exact ⟨U,hU,⟨Finset.Subset.trans hU (residual_subset j),⟨_,hu⟩,hw⟩,(a,c),hu,
    fun he => hn ((mem_pairs _ _).mp (Finset.inl_mem_disjSum.mp he))⟩
end Fourth
end Separation.Geometry
