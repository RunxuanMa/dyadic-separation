import Separation.Trace
import Separation.Distance
import Separation.Envelope

/-! Actual supremum values for a finite Euclidean configuration.
All perturbations in this module are increments of squared separation. -/
noncomputable section
namespace Separation.Geometry
open Deletion Filter Topology Set Distance
open scoped RealInnerProductSpace

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ)

def maximumScore (K : Set (V → E)) := sSup (score T '' K)

def deficit (h : ℝ) : ℝ :=
  maximumScore T (Trace n b s) - maximumScore T (Level n b s h)

def Winners : Set (V → E) :=
  {x ∈ Trace n b s | score T x = maximumScore T (Trace n b s)}

variable [Fintype V]
def rounds (x : V → E) : ℕ := depth (model x n) (active x n b s)

def bestDepth := sInf (rounds n b s '' Winners T n b s)

omit [InnerProductSpace ℝ E] [Fintype V] in
theorem score_continuous : Continuous (score T : (V → E) → ℝ) := by
  unfold score
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i.1).sub (continuous_apply i.2)).norm

omit [InnerProductSpace ℝ E] [Fintype V] in
theorem attained {K : Set (V → E)} (hc : IsCompact K) (hn : K.Nonempty) :
    (∃ x ∈ K, score T x = maximumScore T K) ∧
    ∀ x ∈ K, score T x ≤ maximumScore T K := by
  have hm := (hc.image (score_continuous T)).isGreatest_sSup (hn.image (score T))
  exact ⟨hm.1,fun x h => hm.2 (mem_image_of_mem _ h)⟩

omit [Fintype V] in
theorem deficit_value (hc : IsCompact (Level (V := V) n b s 0))
    (ht : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b s x u) :
    Value (RealFeas (V := V) n b s)
      (fun y => maximumScore T (Trace n b s) - score T y) (deficit T n b s) := by
  obtain ⟨x,u,hu,hf⟩ := ht
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have ht' : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [hp,ht'.eventually_lt_const hu] with h hh hlt
  have hsub : Level (V := V) n b s h ⊆ Level n b s 0 :=
    fun _ hy => trace_subset_level n b s (mem_trace_of_positive _ n b s hh hy)
  have hch := hc.of_isClosed_subset (isClosed_level n b s h) hsub
  have hx : x ∈ Level n b s h :=
    ⟨fun i j hij => (add_le_add_left hlt.le s).trans (hf.1 i j hij),hf.2⟩
  obtain ⟨⟨y,hy,he⟩,hub⟩ := attained T hch ⟨x,hx⟩
  exact ⟨⟨y,hy,congrArg (_ - ·) he⟩,fun z hz => sub_le_sub_left (hub z hz) _⟩

theorem min_rounds (hc : IsCompact (Level (V := V) n b s 0))
    (ht : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b s x u) :
    ∃ x ∈ Winners T n b s, rounds n b s x = bestDepth T n b s := by
  obtain ⟨x,u,hu,hf⟩ := ht
  obtain ⟨y,hy,he⟩ := (attained T (isCompact_trace n b s hc)
    ⟨x,mem_trace_of_positive x n b s hu hf⟩).1
  have hn : (Winners T n b s).Nonempty := ⟨y,hy,he⟩
  exact Nat.sInf_mem (hn.image (rounds n b s))

variable [Fintype F] [FiniteDimensional ℝ E]
theorem trace_local_max {x : V → E} (hc : IsCompact (Level (V := V) n b s 0))
    (hx : x ∈ Winners T n b s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      Contact.Feasible (A x) D (B n) (pairs (active x n b s)) (walls (active x n b s)) z 0 →
      shift T x z ≤ score T x := by
  have ho := (isClosed_level_sdiff_trace (V := V) n b s).isOpen_compl
  obtain ⟨a,ha,hball⟩ := Metric.isOpen_iff.mp ho x (fun h => h.2 hx.1)
  obtain ⟨c,hh,chart⟩ := local_chart x n b s (trace_subset_level n b s hx.1)
  refine ⟨min a c,lt_min ha hh,?_⟩
  intro z hz hf
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp hz
  have hmem : x + z ∈ Metric.ball x a := by simpa [Metric.mem_ball,dist_eq_norm]
  have hy : x + z ∈ Trace n b s := by
    by_contra h
    exact hball hmem ⟨(chart z 0 hz₂ le_rfl hh).mp hf,h⟩
  rw [hx.2]
  exact (attained T (isCompact_trace n b s hc) ⟨x,hx.1⟩).2 _ hy

omit [Fintype F] [FiniteDimensional ℝ E] in
theorem slack_plateau {x : V → E} (hc : IsCompact (Level (V := V) n b s 0))
    (hx : x ∈ Winners T n b s) (hslack : ¬ (pairs (active x n b s)).Nonempty) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, deficit T n b s h = 0 := by
  have hf : RealFeas n b s x 0 := trace_subset_level n b s hx.1
  have ht : Tendsto (fun h : ℝ => s+h) (𝓝[>] 0) (𝓝 (s+0)) :=
    tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
  have ev : ∀ᶠ h : ℝ in 𝓝[>] 0, RealFeas n b s x h := by
    have hpair : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → s+h ≤ ‖x i-x j‖^2 := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases hij : i = j
      · exact Eventually.of_forall (fun _ h => (h hij).elim)
      have hl : s+0 < ‖x i-x j‖^2 := (hf.1 i j hij).lt_of_ne (by
        intro he
        exact hslack ⟨(i,j),(mem_pairs _ _).mpr ⟨hij,by simpa using he.symm⟩⟩)
      exact (ht.eventually_lt_const hl).mono (fun _ hh _ => hh.le)
    exact hpair.mono fun _ hp => ⟨hp,hf.2⟩
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨u,hu,hu'⟩ := (hp.and ev).exists
  filter_upwards [hp,ev,deficit_value T n b s hc ⟨x,u,hu,hu'⟩] with h hh hf' hv
  obtain ⟨y,hy,he⟩ := hv.1
  apply le_antisymm
  · simpa [hx.2] using hv.2 x hf'
  · rw [← he]
    exact sub_nonneg.mpr ((attained T (isCompact_trace n b s hc) ⟨x,hx.1⟩).2 y
      (mem_trace_of_positive y n b s hh hy))

end Separation.Geometry
