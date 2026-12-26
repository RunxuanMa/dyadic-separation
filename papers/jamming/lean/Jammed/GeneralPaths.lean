import Jammed.GeneralPhysical
import Mathlib.Topology.UnitInterval

/-! # Continuous motions and the first-order criterion

An isolated point cannot be left along a continuous path. For the packing
constraints, a nonzero velocity already supplies a straight escape path.
No differentiability assumption is made on arbitrary paths.
-/

noncomputable section
namespace Jammed
open Filter Topology

/-- Every continuous motion from x in the feasible set is constant. -/
def PathFixed {X : Type*} [TopologicalSpace X] (F : X → Prop) (x : X) : Prop :=
  ∀ γ : unitInterval → X, Continuous γ → γ 0 = x → (∀ t, F (γ t)) → ∀ t, γ t = x

theorem pathFixed_of_isolated {X : Type*} [TopologicalSpace X] [T2Space X]
    {F : X → Prop} {x : X} (hx : ∀ᶠ y in 𝓝 x, F y → y = x) : PathFixed F x := by
  intro γ hc h0 hf
  let S : Set unitInterval := {t | γ t = x}
  have ho : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    have h : Tendsto γ (𝓝 t) (𝓝 x) := (show γ t = x from ht) ▸ hc.tendsto t
    exact (h.eventually hx).mono fun u hu => hu (hf u)
  have hs : IsClopen S := ⟨isClosed_eq hc continuous_const, ho⟩
  have ha := hs.eq_univ ⟨0, h0⟩
  intro t
  exact show t ∈ S by rw [ha]; exact Set.mem_univ t

variable {I A : Type*} [Fintype A] [Finite I] {W q r : ℝ} {x : I → A → ℝ}

/-- For the centre box, pathwise and first-order rigidity are equivalent. -/
theorem rigid_iff_pathFixed (hx : Feasible W q x) :
    Rigid W q x ↔ PathFixed (Feasible W q) x := by
  refine ⟨fun hr => pathFixed_of_isolated hr.isolated, ?_⟩
  intro h v hv
  obtain ⟨ε, hε, hf⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hv.eventually_feasible hx)
  have he : 0 < ε := hε
  let γ := fun t : unitInterval => x + ((t : ℝ) * ε) • v
  have hc : Continuous γ := continuous_const.add
    ((continuous_subtype_val.mul continuous_const).smul continuous_const)
  have h0 : γ 0 = x := by simp [γ]
  have hg (t : unitInterval) : Feasible W q (γ t) := by
    rcases (unitInterval.nonneg t).eq_or_lt with ht | ht
    · simpa only [γ, ← ht, zero_mul, zero_smul, add_zero] using hx
    · exact hf ⟨mul_pos ht he, mul_le_of_le_one_left he.le (unitInterval.le_one t)⟩
  have h1 : x + ε • v = x := by simpa [γ] using h γ hc h0 hg 1
  have hz : v = 0 := (smul_eq_zero.mp (add_left_cancel (h1.trans (add_zero x).symm))).resolve_left
    he.ne'
  simp [hz]

namespace Physical

/-- For unit-cube packings at positive centre-box width the no-path test
is exactly strict local maximality of the physical radius. -/
theorem strictMaximum_iff_pathFixed [Nonempty I] [Nonempty A] (hp : Packing r x)
    (hr : 0 ≤ r) (hw : r < 1/2) : StrictMaximum r x ↔ PathFixed (Packing r) x := by
  constructor
  · intro hj
    apply pathFixed_of_isolated
    filter_upwards [hj] with y hy hf
    exact (hy r le_rfl hf).1
  · intro h
    apply (strictMaximum_iff hp hr hw).mpr
    apply (rigid_iff_pathFixed (packing_iff.mp hp)).mpr
    intro γ hc h0 hf t
    have hg (u : unitInterval) : Packing r (place r (γ u)) :=
      packing_iff.mpr (by simpa only [center_place] using hf u)
    have he := h (fun u => place r (γ u)) ((continuous_place r).comp hc)
      (by simp only [h0, place_center]) hg t
    simpa only [center_place] using congrArg (center r) he

end Physical
end Jammed
