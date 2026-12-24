import Separation.Maxima
import Separation.Param
import Separation.Exclusion

/-! # Right-hand classification for the Euclidean distance sum
The parameter s in 'squared_dyadic' is a squared threshold. In
'right_classification' it is the ordinary separation. The underlying
space is any finite-dimensional real inner product space. -/
noncomputable section
namespace Separation.Geometry
open Deletion Filter Topology Set Distance
open scoped RealInnerProductSpace

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  (T : Finset (V × V)) (n : F → E) (b : F → ℝ)

structure PairList : Prop where
  existsPair : T.Nonempty
  proper : ∀ e ∈ T, e.1 ≠ e.2
  covers : ∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T

/-- The container lies in no affine line. -/
def Wide : Prop :=
  ∀ p e : E, e ≠ 0 → ∃ y, (∀ f, b f ≤ ⟪n f,y⟫) ∧ ¬∃ t : ℝ, y-p = t • e

variable {T n b} {s : ℝ}

theorem winner_rate (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0))
    {x : V → E} (hx : x ∈ Winners T n b s) (ha : (pairs (active x n b s)).Nonempty) :
    LocalRate (RealFeas n b s) (fun y => maximumScore T (Trace n b s) - score T y) x
      (rounds n b s x) := by
  obtain ⟨hp,he⟩ := (mem_trace_iff x n b s).mp hx.1
  have hdis : ∀ e ∈ T, x e.1 ≠ x e.2 := by
    intro e hem h
    have hh := hp.1 _ _ (ht.proper e hem)
    rw [h,sub_self,norm_zero] at hh
    linarith
  have hneg := negative_of_max hp hw hdis ht.existsPair ht.covers (trace_local_max T n b s hc hx)
  have hd := Distance.derivative hdis
  have ho := exactOrder_of_empty_core x n (active x n b s) ha he
  refine ho.transfer (local_chart x n b s hp) ?_ ?_
  · simpa [shift,hx.2] using Contact.sharpness D hneg hd
  · obtain ⟨L,hL,c,hc',hl⟩ := Contact.score_lipschitz hd
    refine ⟨L,hL,c,hc',fun z hz => ?_⟩
    simpa [shift,hx.2] using (le_abs_self _).trans (hl z hz)

/-- The smallest deletion depth among *all* right-trace maximizers
determines the global two-sided loss bound. -/
theorem squared_dyadic (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b s x u)
    (hact : ∀ x ∈ Winners T n b s, (pairs (active x n b s)).Nonempty) :
    bestDepth T n b s ≤ Nat.card V - 1 ∧
    TwoSided (deficit T n b s) (exponent (bestDepth T n b s)) := by
  obtain ⟨x,hx,he⟩ := min_rounds T n b s hc hroom
  have hK := isCompact_trace n b s hc
  have hb := (attained T hK ⟨x,hx.1⟩).2
  rw [← he]
  refine ⟨depth_le_card_sub_one _ _,?_⟩
  refine global_order hK (fun y h hh hy => mem_trace_of_positive y n b s hh hy)
    (continuous_const.sub (score_continuous T)) (fun y hy => sub_nonneg.mpr (hb y hy))
    (deficit_value T n b s hc hroom) (rounds n b s) ?_ hx.1 (sub_eq_zero.mpr hx.2.symm) ?_
  · intro y hy hz
    have hw' : y ∈ Winners T n b s := ⟨hy,(sub_eq_zero.mp hz).symm⟩
    exact winner_rate ht hw hs hc hw' (hact y hw')
  · intro y hy hz
    rw [he]
    exact Nat.sInf_le (mem_image_of_mem _ (show y ∈ Winners T n b s from
      ⟨hy,(sub_eq_zero.mp hz).symm⟩))

/-- Loss relative to the right trace, at ordinary spacing s+h. -/
def rightLoss (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s h : ℝ) :=
  deficit T n b (s^2) (2*s*h+h^2)

/-- Exhaustive alternative in the ordinary parameter. Existence of a
Puiseux expansion is not a premise for the two-sided estimate. -/
theorem right_classification (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, rightLoss T n b s h = 0) ∨
    (bestDepth T n b (s^2) ≤ Nat.card V - 1 ∧
      TwoSided (rightLoss T n b s) (exponent (bestDepth T n b (s^2)))) := by
  by_cases hact : ∀ x ∈ Winners T n b (s^2), (pairs (active x n b (s^2))).Nonempty
  · obtain ⟨hb,hr⟩ := squared_dyadic ht hw (sq_pos_of_pos hs) hc hroom hact
    exact Or.inr ⟨hb,hr.distance hs (exp_pos _)⟩
  · push_neg at hact
    obtain ⟨x,hx,ha⟩ := hact
    exact Or.inl ((squared_increment_tendsto hs).eventually (slack_plateau T n b _ hc hx ha))

theorem leading_exponent (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u)
    {p a : ℝ} (ha : a ≠ 0)
    (hl : Tendsto (fun h => rightLoss T n b s h / h^p) (𝓝[>] 0) (𝓝 a)) :
    0 < a ∧ p = exponent (bestDepth T n b (s^2)) ∧ bestDepth T n b (s^2) ≤ Nat.card V - 1 := by
  by_cases hact : ∀ x ∈ Winners T n b (s^2), (pairs (active x n b (s^2))).Nonempty
  · obtain ⟨hb,hr⟩ := squared_dyadic ht hw (sq_pos_of_pos hs) hc hroom hact
    obtain ⟨hap,hp⟩ := hr.distance_leading hs (exp_pos _) ha hl
    exact ⟨hap,hp,hb⟩
  push_neg at hact
  obtain ⟨x,hx,ha'⟩ := hact
  have hz : ∀ᶠ h : ℝ in 𝓝[>] 0, rightLoss T n b s h = 0 :=
    (squared_increment_tendsto hs).eventually (slack_plateau T n b _ hc hx ha')
  have hz' : Tendsto (fun h => rightLoss T n b s h / h^p) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hz.mono fun h he => by simp [he])
  exact (ha (tendsto_nhds_unique hl hz')).elim

end Separation.Geometry
