import Jammed.AlphabetMotion

/-! # A nonzero velocity yields an actual straight motion

Inactive pairs stay separated by continuity. A contact has nonnegative
first-order rate and nonnegative quadratic term. The fixed outer points
are retained exactly.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Filter Topology Metric

variable {S : Finset Pt}

theorem straight_motion (hs : Feasible S) {u : Pose S} (hu : Cone S u) :
    ∀ᶠ t : ℝ in 𝓝[≥] 0, Candidate S (original S + t • u) := by
  have hslack : ∀ᶠ t : ℝ in 𝓝[≥] 0, ∀ p q : ↥(total S), 8 < dist2 p.val q.val →
      8 < dist2 ((original S + t • u) p) ((original S + t • u) q) := by
    apply eventually_all.mpr
    intro p
    apply eventually_all.mpr
    intro q
    apply eventually_all.mpr
    intro hpq
    have hc : Continuous (fun t : ℝ =>
        dist2 ((original S + t • u) p) ((original S + t • u) q)) := by
      unfold dist2
      fun_prop
    have he := (hc.tendsto 0).mono_left
      (show 𝓝[≥] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
    apply he.eventually_const_lt
    simpa [original] using hpq
  have htime : ∀ᶠ t : ℝ in 𝓝[≥] 0, 0 ≤ t := self_mem_nhdsWithin
  filter_upwards [htime,hslack] with t ht h
  constructor
  · intro i
    rw [Pi.add_apply,Pi.smul_apply,hu.rim,smul_zero,add_zero]
    rfl
  · intro p q hpq
    have h₀ : 8 ≤ dist2 p.val q.val := (initial hs).sep p q hpq
    rcases h₀.eq_or_lt with hd | hd
    · rw [step_dist,← hd]
      apply le_add_of_nonneg_right
      exact mul_nonneg ht (add_nonneg (mul_nonneg zero_le_two (hu.pair p q hd.symm))
        (mul_nonneg ht (by unfold dist2; positivity)))
    · exact (h p q hd).le

theorem fixed_of_still (hs : Feasible S) (hm : Still S) : Fixed S := by
  intro v hc hf
  let u : Pose S := fun p => v p.val
  have hu : Cone S u :=
    ⟨hf,fun p q hpq => hc _ p.property _ q.property hpq⟩
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhdsWithin_iff.mp (straight_motion hs hu)
  let x : ℝ → Pose S := fun t => original S + t • u
  have hd : 0 < ε/2 := by positivity
  have hx : Continuous x := by unfold x; fun_prop
  have hcan : ∀ t ∈ Set.Icc 0 (ε/2), Candidate S (x t) := by
    intro t ht
    apply hball
    refine ⟨?_,ht.1⟩
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hε)
  have h := hm _ hd x hx.continuousOn (by simp [x]) hcan (ε/2) ⟨hd.le,le_rfl⟩
  have hz : (ε/2) • u = 0 := add_left_cancel (h.trans (add_zero _).symm)
  have he := (smul_eq_zero.mp hz).resolve_left hd.ne'
  intro p hp
  exact congrFun he ⟨p,Finset.mem_union_left _ hp⟩

theorem isolated_iff_fixed (hs : Feasible S) : Isolated S ↔ Fixed S :=
  ⟨fun hi => fixed_of_still hs (still_of_isolated hi),isolated_of_fixed⟩

theorem still_iff_fixed (hs : Feasible S) : Still S ↔ Fixed S :=
  ⟨fixed_of_still hs, fun hf => still_of_isolated (isolated_of_fixed hf)⟩

end Jammed.Plane.Alphabet
