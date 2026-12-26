import Jammed.GeneralContacts
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-! # Local geometry of the centre constraints

There are finitely many strict inequalities to preserve. A feasible velocity
therefore yields a genuine straight motion for all sufficiently small positive
times, even when some contacts have zero first variation.
-/

noncomputable section
namespace Jammed
open Filter Topology

variable {I A : Type*} [Fintype A] {W q : ℝ} {x v : I → A → ℝ}

/-- The local uniqueness condition, used together with feasibility at x. -/
def Isolated (W q : ℝ) (x : I → A → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, Feasible W q y → y = x

/-- Strict inequalities at x persist at y. -/
structure Slack (W q : ℝ) (x y : I → A → ℝ) : Prop where
  lo : ∀ i a, 0 < x i a → 0 < y i a
  hi : ∀ i a, x i a < W → y i a < W
  pair : ∀ i j, q < DistSq x i j → q < DistSq y i j

theorem continuous_distSq (i j : I) :
    Continuous (fun y : I → A → ℝ => DistSq y i j) := by
  unfold DistSq
  fun_prop

theorem continuous_pairRate (x : I → A → ℝ) (i j : I) :
    Continuous (fun v : I → A → ℝ => PairRate x v i j) := by
  unfold PairRate
  fun_prop

omit [Fintype A] in
theorem tendsto_step (x v : I → A → ℝ) :
    Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using (ht.smul (tendsto_const_nhds (x := v))).const_add x

/-- No new contacts can arise compared with x if its strict inequalities persist. -/
theorem Slack.activeLE {y : I → A → ℝ} (h : Slack W q x y) (hx : Feasible W q x) :
    ActiveLE W q y W q x := by
  constructor
  · intro i a ha
    exact ((hx.box i a).1.eq_or_lt.resolve_right fun hp => (h.lo i a hp).ne' ha).symm
  · intro i a ha
    exact (hx.box i a).2.eq_or_lt.resolve_right fun hp => (h.hi i a hp).ne ha
  · intro i j hij he
    exact ((hx.sep i j hij).eq_or_lt.resolve_right fun hp => (h.pair i j hp).ne' he).symm

/-- A nonconstant admissible velocity difference strictly opens that contact. -/
theorem Motion.open_pair (hv : Motion W q x v) {i j : I} (hij : i ≠ j)
    (he : DistSq x i j = q) (hd : v i ≠ v j) {t : ℝ} (ht : 0 < t) :
    q < DistSq (x + t • v) i j := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hd
  have hp : 0 < DistSq v i j := by
    apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
    exact ⟨a, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr ha)⟩
  rw [distSq_step, he]
  exact lt_add_of_pos_right _ (mul_pos ht (add_pos_of_nonneg_of_pos
    (mul_nonneg zero_le_two (hv.pair i j hij he)) (mul_pos ht hp)))

variable [Finite I]

theorem eventually_slack (W q : ℝ) (x : I → A → ℝ) : ∀ᶠ y in 𝓝 x, Slack W q x y := by
  have hc (i : I) (a : A) : Tendsto (fun y : I → A → ℝ => y i a) (𝓝 x) (𝓝 (x i a)) :=
    ((continuous_apply a).comp (continuous_apply i)).tendsto x
  have hl : ∀ᶠ y in 𝓝 x, ∀ i a, 0 < x i a → 0 < y i a :=
    eventually_all.mpr fun i => eventually_all.mpr fun a =>
      eventually_all.mpr fun h => (hc i a).eventually_const_lt h
  have hu : ∀ᶠ y in 𝓝 x, ∀ i a, x i a < W → y i a < W :=
    eventually_all.mpr fun i => eventually_all.mpr fun a =>
      eventually_all.mpr fun h => (hc i a).eventually_lt_const h
  have hp : ∀ᶠ y in 𝓝 x, ∀ i j, q < DistSq x i j → q < DistSq y i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun h => ((continuous_distSq i j).tendsto x).eventually_const_lt h
  filter_upwards [hl, hu, hp] with y hy hz hw
  exact ⟨hy, hz, hw⟩

theorem Motion.eventually_feasible (hv : Motion W q x v) (hx : Feasible W q x) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Feasible W q (x + t • v) := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  filter_upwards [hp, (tendsto_step x v).eventually (eventually_slack W q x)] with t ht hs
  constructor
  · intro i a
    constructor
    · rcases (hx.box i a).1.eq_or_lt with h | h
      · change 0 ≤ x i a + t * v i a
        exact add_nonneg h.le (mul_nonneg ht.le (hv.lo i a h.symm))
      · exact (hs.lo i a h).le
    · rcases (hx.box i a).2.eq_or_lt with h | h
      · change x i a + t * v i a ≤ W
        exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le
          (hv.hi i a h))).trans h.le
      · exact (hs.hi i a h).le
  · intro i j hij
    rcases (hx.sep i j hij).eq_or_lt with h | h
    · rw [distSq_step, ← h]
      exact le_add_of_nonneg_right (mul_nonneg ht.le (add_nonneg
        (mul_nonneg zero_le_two (hv.pair i j hij h.symm))
        (mul_nonneg ht.le (distSq_nonneg v i j))))
    · exact (hs.pair i j h).le

/-- Isolation forces all admissible velocities to vanish. -/
theorem Isolated.rigid (hi : Isolated W q x) (hx : Feasible W q x) : Rigid W q x := by
  intro v hv
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hf, hu⟩ := (hp.and ((hv.eventually_feasible hx).and
    ((tendsto_step x v).eventually hi))).exists
  have he : t • v = 0 := add_left_cancel ((hu hf).trans (add_zero x).symm)
  have hz : v = 0 := (smul_eq_zero.mp he).resolve_left ht.ne'
  simp [hz]

end Jammed
