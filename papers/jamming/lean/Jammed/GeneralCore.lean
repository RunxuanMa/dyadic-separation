import Jammed.GeneralIsolation
import Jammed.GeneralMinimal

/-! # Weak spacing maxima and rigid subpackings at the original positions

An open neighborhood permits us to minimize the number of contacts and
then move slightly from the minimizer. Restricting the active list recovers
the rigid labels at their *original* positions. This supplies the reduction
for counting heights of weak maxima, including packings with rattlers.
-/

noncomputable section
namespace Jammed
open Filter Topology

variable {I A : Type*} [Fintype A] {W U q p : ℝ} {x y : I → A → ℝ}

/-- No nearby configuration in the fixed centre box has a larger spacing.
Feasibility at x is always a separate premise. -/
def WeakMax (W q : ℝ) (x : I → A → ℝ) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ p, q < p → ¬ Feasible W p y

/-- Rigid subpacking with nonempty label set, in the original box. -/
def Core (W q : ℝ) (x : I → A → ℝ) (S : Finset I) : Prop :=
  S.Nonempty ∧ Rigid W q (fun i : S => x i)

theorem Feasible.weaken (hy : Feasible W p y) (hq : q ≤ p) : Feasible W q y :=
  ⟨hy.box, fun i j h => hq.trans (hy.sep i j h)⟩

/-- A weak maximum on a subfamily precludes local improvement on the whole. -/
theorem WeakMax.of_restrict (S : Finset I)
    (h : WeakMax W q (fun i : S => x i)) : WeakMax W q x := by
  have hc : Continuous (fun y : I → A → ℝ => fun i : S => y i) :=
    continuous_pi fun _ => continuous_apply _
  filter_upwards [(hc.tendsto x).eventually h] with y hy p hp hf
  exact hy p hp (hf.restrict S)

/-- For a finite family, failure of strict improvement at a single point
requires at least one contact. -/
theorem Feasible.contact_of_no_improvement [Finite I] (hx : Feasible W q x)
    (h : ∀ p, q < p → ¬ Feasible W p x) : ∃ i, Incident q x i := by
  by_contra hn
  have hp : ∀ᶠ p : ℝ in 𝓝[>] q, q < p := self_mem_nhdsWithin
  have ht : Tendsto (fun p : ℝ => p) (𝓝[>] q) (𝓝 q) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs : ∀ᶠ p : ℝ in 𝓝[>] q, ∀ i j, i ≠ j → p ≤ DistSq x i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun hij => ?_
    have hlt := (hx.sep i j hij).lt_of_ne (fun he => hn ⟨i, j, hij, he.symm⟩)
    exact (ht.eventually_lt_const hlt).mono fun _ h' => h'.le
  obtain ⟨p, hq, he⟩ := (hp.and hs).exists
  exact h p hq ⟨hx.box, he⟩

/-- A weak maximum has a nonempty rigid subpacking at the same labelled
coordinates. No positivity hypotheses are needed in this direction. -/
theorem WeakMax.exists_core [Finite I] (h : WeakMax W q x) (hx : Feasible W q x) :
    ∃ S : Finset I, Core W q x S := by
  classical
  letI := Fintype.ofFinite I
  obtain ⟨U, hu, ho, hxu⟩ := eventually_nhds_iff.mp ((eventually_slack W q x).and h)
  obtain ⟨y, hy, hf, hs⟩ := hx.exists_equalOnContacts ho hxu
  obtain ⟨i, hi⟩ := hf.contact_of_no_improvement (hu y hy).2
  have hr := hs.rigid_endpoints
  have hle := ((hu y hy).1.activeLE hx).restrict (endpoints q y)
  have he := hr.eq_of_activeLE hle le_rfl le_rfl
  exact ⟨endpoints q y, ⟨i, (mem_endpoints i).mpr hi⟩, he ▸ hr⟩

variable [Nonempty A]

/-- A positive box width rules out a one-ball obstruction lacking contacts. -/
theorem Rigid.weakMax [Finite I] [Nonempty I] (hr : Rigid W q x) (hW : 0 < W) :
    WeakMax W q x := by
  obtain ⟨i, j, hij, he⟩ := hr.exists_contact hW
  filter_upwards [hr.isolated] with y hi p hp hy
  obtain rfl := hi (hy.weaken hp.le)
  exact hp.not_ge (he ▸ hy.sep i j hij)

theorem Core.weakMax {S : Finset I} (hs : Core W q x S) (hW : 0 < W) :
    WeakMax W q x := by
  obtain ⟨i, hi⟩ := hs.1
  letI : Nonempty S := ⟨⟨i, hi⟩⟩
  exact WeakMax.of_restrict S (hs.2.weakMax hW)

theorem weakMax_iff_exists_core [Finite I] (hW : 0 < W) (hx : Feasible W q x) :
    WeakMax W q x ↔ ∃ S : Finset I, Core W q x S :=
  ⟨fun h => h.exists_core hx, fun ⟨_, hs⟩ => hs.weakMax hW⟩

/-- A weak maximum with a contained contact list cannot have the greater
height in the same box. No rigidity or maximality is required at y. -/
theorem WeakMax.spacing_le [Finite I] (h : WeakMax W q x) (hx : Feasible W q x)
    (hW : 0 < W) (hxy : ActiveLE W q x W p y) : q ≤ p := by
  by_contra! hlt
  obtain ⟨S, hs, hr⟩ := h.exists_core hx
  obtain ⟨k, hk⟩ := hs
  letI : Nonempty S := ⟨⟨k, hk⟩⟩
  have hl := hxy.restrict S
  have he := hr.eq_of_activeLE hl le_rfl hlt.le
  obtain ⟨i, j, hij, hq⟩ := hr.exists_contact hW
  have hp := hl.pair i j hij hq
  rw [← he, hq] at hp
  exact hlt.ne' hp

/-- The same argument recovers the box size when q is fixed. -/
theorem WeakMax.width_ge [Finite I] (h : WeakMax W q x) (hx : Feasible W q x)
    (hxy : ActiveLE W q x U q y) : U ≤ W := by
  by_contra! hlt
  obtain ⟨S, hs, hr⟩ := h.exists_core hx
  obtain ⟨k, hk⟩ := hs
  letI : Nonempty S := ⟨⟨k, hk⟩⟩
  have hl := hxy.restrict S
  have he := hr.eq_of_activeLE hl hlt.le le_rfl
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨i, hw⟩ := hr.exists_upper a
  have hu := hl.hi i a hw
  exact hlt.ne (hw.symm.trans ((congrFun (congrFun he i) a).trans hu))

end Jammed
