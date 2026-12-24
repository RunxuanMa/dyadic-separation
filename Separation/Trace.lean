import Separation.Geometry

/-!
# The right trace and local constancy of the rigid core

All strict superlevels are taken in the original affine-walled Euclidean
system. The closure of their union is clopen relative to the base level.
The stronger result is local constancy of the rigid core together with
its positions, without an assumption on the interior of the container.
-/

noncomputable section
namespace Separation.Geometry

open Deletion Filter Topology Set
open scoped RealInnerProductSpace

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : V → E) (n : F → E) (b : F → ℝ) (s : ℝ)

/-- Feasible level with squared threshold s + h. -/
def Level (h : ℝ) : Set (V → E) := {x | RealFeas n b s x h}

/-- Closure in the configuration space of all strict improvements. -/
def Trace : Set (V → E) := closure {x : V → E | ∃ h : ℝ, 0 < h ∧ RealFeas n b s x h}

theorem isClosed_level (h : ℝ) : IsClosed (Level (V := V) n b s h) := by
  change IsClosed ({x : V → E | ∀ i j, i ≠ j → s+h ≤ ‖x i - x j‖^2} ∩
    {x : V → E | ∀ i f, b f ≤ ⟪n f, x i⟫})
  simp only [setOf_forall]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (((continuous_apply i).sub (continuous_apply j)).norm.pow 2)
  · exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.inner (continuous_apply i))

theorem isClosed_trace : IsClosed (Trace (V := V) n b s) := isClosed_closure

theorem mem_trace_of_positive {h : ℝ} (hh : 0 < h) (hf : RealFeas n b s P h) :
    P ∈ Trace n b s := subset_closure ⟨h,hh,hf⟩

theorem trace_subset_level : Trace (V := V) n b s ⊆ Level n b s 0 := by
  refine closure_minimal ?_ (isClosed_level n b s 0)
  rintro x ⟨h,hh,hf⟩
  exact ⟨fun i j hij => (add_le_add_left hh.le s).trans (hf.1 i j hij),hf.2⟩

theorem isCompact_trace (hc : IsCompact (Level (V := V) n b s 0)) :
    IsCompact (Trace (V := V) n b s) :=
  hc.of_isClosed_subset (isClosed_trace n b s) (trace_subset_level n b s)

variable [Fintype V] [Fintype F] [FiniteDimensional ℝ E]

theorem mem_trace_iff :
    P ∈ Trace n b s ↔ RealFeas n b s P 0 ∧ core (model P n) (active P n b s) = ∅ := by
  constructor
  · intro hm
    have hp : RealFeas n b s P 0 := trace_subset_level n b s hm
    refine ⟨hp,?_⟩
    by_contra hn
    obtain ⟨r,hr,hu⟩ := (no_gain_iff_core_nonempty P n b s hp).mpr hn
    obtain ⟨y,⟨h,hh,hy⟩,hd⟩ := Metric.mem_closure_iff.mp hm r hr
    rw [dist_comm,dist_eq_norm] at hd
    exact hu (y-P) h hd hh (by simpa using hy)
  · rintro ⟨hp,he⟩
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨c,hc,δ,hδ,ho⟩ := opens_of_empty_core P n b s hp he
    obtain ⟨u,hu,hd⟩ := exists_between (lt_min hr hδ)
    obtain ⟨z,hz,hf⟩ := ho u hu (lt_min_iff.mp hd).2
    refine ⟨P+z, ⟨_,by positivity,hf⟩,?_⟩
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact hz.trans_lt (lt_min_iff.mp hd).1


section Stability
omit [FiniteDimensional ℝ E]

omit [Fintype F] in
private theorem rigid_edge_in_core (S : State V F) (I : Set V) (hr : Rigid (model P n) S I)
    {i j : V} (hi : i ∈ I) (hj : j ∈ I) (he : S.graph.Adj i j) :
    i ∈ core (model P n) S := by
  have h : ∀ k, (iterate (model P n) S k).graph.Adj i j := by
    intro k
    induction k with
    | zero => exact he
    | succ k ih =>
      exact rigid_pair_survives _ _ ((rigid_iterate_iff _ _ I k).mpr hr) hi hj ih
  exact ⟨j,h (depth (model P n) S + 1)⟩

omit [Fintype V] [Fintype F] in
private theorem initial_edge (S : State V F) {i j : V}
    (k : ℕ) (h : (iterate (model P n) S k).graph.Adj i j) : S.graph.Adj i j := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih h.1

omit [Fintype F] in
/-- Sites fixed on the core retain every contact internal to the core.
This yields inclusion without any assumption on the wall normals. -/
theorem core_transfer (Q : V → E)
    (hf : ∀ i ∈ core (model P n) (active P n b s), P i = Q i) :
    core (model P n) (active P n b s) ⊆ core (model Q n) (active Q n b s) := by
  let I := core (model P n) (active P n b s)
  have hpair (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ I)
      (he : (active P n b s).graph.Adj i j) : (active Q n b s).graph.Adj i j := by
    exact ⟨he.1,by rw [← hf i hi,← hf j hj,he.2]⟩
  have hr : Rigid (model Q n) (active Q n b s) I := by
    intro v hv
    apply core_rigid (model P n) (active P n b s) v
    constructor
    · intro i hi j hj he
      have h := hv.1 i hi j hj (hpair i hi j hj he)
      simpa only [row,model,hf i hi,hf j hj] using h
    · intro i hi f hw
      have he : (active Q n b s).walls i f := by
        change ⟪n f, Q i⟫ = b f
        rw [← hf i hi]
        exact hw
      exact hv.2 i hi f he
  intro i hi
  obtain ⟨j,he⟩ := hi
  have hi : i ∈ I := ⟨j,he⟩
  have hj : j ∈ I := ⟨i,he.symm⟩
  have he' := initial_edge P n (active P n b s) (depth (model P n) (active P n b s) + 1) he
  exact rigid_edge_in_core Q n _ I hr hi hj (hpair i hi j hj he')

omit [Fintype V] [Fintype F] in
/-- Whenever every contact at Q is also a contact at P, the chord Q-P is
admissible at Q. At a common pair the derivative is the squared norm of
the relative chord, and at a common wall it is zero. -/
theorem chord_admissible (Q : V → E)
    (hp : (active Q n b s).graph ≤ (active P n b s).graph)
    (hw : ∀ i f, (active Q n b s).walls i f → (active P n b s).walls i f) :
    Admissible (model Q n) (active Q n b s) (Q-P) := by
  constructor
  · intro i j he
    have h := pair_gain Q (i,j) (P-Q)
    change ‖(Q i + (P i - Q i)) - (Q j + (P j - Q j))‖ ^ 2 =
      ‖Q i - Q j‖ ^ 2 + (A Q (i,j) (P-Q) + ‖D (i,j) (P-Q)‖ ^ 2) at h
    rw [add_sub_cancel, add_sub_cancel, he.2, (hp he).2, ← neg_sub Q P,
      map_neg, row_eq Q n] at h
    change s = s + (-(2 * row (model Q n) (Q-P) i j) + ‖D (i,j) (-(Q-P))‖ ^ 2) at h
    linarith [sq_nonneg ‖D (i,j) (-(Q-P))‖]
  · intro i f he
    change 0 ≤ ⟪n f, Q i - P i⟫
    have h₁ : ⟪n f, Q i⟫ = b f := he
    have h₂ : ⟪n f, P i⟫ = b f := hw i f he
    rw [inner_sub_right,h₁,h₂,sub_self]



/-- New contacts cannot appear sufficiently near a fixed base point.
No feasibility assumption is needed. -/
theorem eventually_fewer_contacts :
    ∀ᶠ Q in 𝓝 P, (active Q n b s).graph ≤ (active P n b s).graph ∧
      ∀ i f, (active Q n b s).walls i f → (active P n b s).walls i f := by
  have hp : ∀ᶠ Q in 𝓝 P, ∀ i j, ‖Q i - Q j‖^2 = s → ‖P i - P j‖^2 = s := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases he : ‖P i - P j‖^2 = s
    · exact Eventually.of_forall fun _ _ => he
    have hc : Continuous (fun Q : V → E => ‖Q i - Q j‖^2) :=
      ((continuous_apply i).sub (continuous_apply j)).norm.pow 2
    exact (hc.continuousAt.eventually_ne he).mono (fun _ h h' => (h h').elim)
  have hw : ∀ᶠ Q in 𝓝 P, ∀ i f, ⟪n f, Q i⟫ = b f → ⟪n f, P i⟫ = b f := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun f => ?_))
    by_cases he : ⟪n f, P i⟫ = b f
    · exact Eventually.of_forall fun _ _ => he
    have hc : Continuous (fun Q : V → E => ⟪n f, Q i⟫) :=
      continuous_const.inner (continuous_apply i)
    exact (hc.continuousAt.eventually_ne he).mono (fun _ h h' => (h h').elim)
  exact (hp.and hw).mono fun _ h =>
    ⟨fun i j hij => ⟨hij.1,h.1 i j hij.2⟩,h.2⟩

/-- The entire nearby core, including its exact positions, is inherited
from the base configuration. -/
theorem eventually_core_subset :
    ∀ᶠ Q in 𝓝 P,
      core (model Q n) (active Q n b s) ⊆ core (model P n) (active P n b s) ∧
      ∀ i ∈ core (model Q n) (active Q n b s), Q i = P i := by
  filter_upwards [eventually_fewer_contacts P n b s] with Q h
  have hv := chord_admissible P n b s Q h.1 h.2
  have he : ∀ i ∈ core (model Q n) (active Q n b s), Q i = P i :=
    fun i hi => sub_eq_zero.mp
      (core_rigid (model Q n) (active Q n b s) (Q-P) (restrict_velocity _ _ hv) i hi)
  exact ⟨core_transfer Q n b s P he, he⟩

end Stability

/-- Equality of the rigid cores and their positions throughout a relative
neighborhood. In particular no core site can start moving locally. -/
theorem locally_constant_core :
    ∀ᶠ Q in 𝓝 P, RealFeas n b s Q 0 →
      core (model Q n) (active Q n b s) = core (model P n) (active P n b s) ∧
      ∀ i ∈ core (model P n) (active P n b s), Q i = P i := by
  obtain ⟨r,hr,hu⟩ := core_fixed P n (active P n b s)
  filter_upwards [eventually_core_subset P n b s, Metric.ball_mem_nhds P hr] with Q h hq
  intro hf
  rw [Metric.mem_ball, dist_eq_norm] at hq
  have hact := active_of_real P n b s (z := Q-P) (h := 0) (by simpa using hf)
  have he : ∀ i ∈ core (model P n) (active P n b s), Q i = P i :=
    fun i hi => sub_eq_zero.mp (hu (Q-P) hq hact i hi)
  exact ⟨Subset.antisymm h.1 (core_transfer P n b s Q (fun i hi => (he i hi).symm)), he⟩


/-- The part of the level which cannot be approximated from higher
thresholds is itself closed in the ambient configuration space. -/
theorem isClosed_level_sdiff_trace :
    IsClosed (Level (V := V) n b s 0 \ Trace n b s) := by
  apply isClosed_iff_frequently.mpr
  intro P hp
  have hP : P ∈ Level n b s 0 :=
    isClosed_iff_frequently.mp (isClosed_level n b s 0) P (hp.mono fun _ h => h.1)
  refine ⟨hP,?_⟩
  intro ht
  obtain ⟨Q,⟨hq,hn⟩,h⟩ := (hp.and_eventually (locally_constant_core P n b s)).exists
  exact hn ((mem_trace_iff Q n b s).mpr
    ⟨hq,(h hq).1.trans ((mem_trace_iff P n b s).mp ht).2⟩)

/-- The right trace is a union of connected components of the original
level, both open and closed in its subspace topology. -/
theorem isClopen_trace :
    IsClopen ((fun x : ↥(Level (V := V) n b s 0) => x.val) ⁻¹' Trace n b s) := by
  refine ⟨(isClosed_trace n b s).preimage continuous_subtype_val,?_⟩
  have he : ((fun x : ↥(Level (V := V) n b s 0) => x.val) ⁻¹' Trace n b s) =
      ((fun x : ↥(Level (V := V) n b s 0) => x.val) ⁻¹'
        (Level n b s 0 \ Trace n b s))ᶜ := by
    ext x
    simp
  rw [he]
  exact ((isClosed_level_sdiff_trace n b s).preimage continuous_subtype_val).isOpen_compl


/-- The rigid core with both labels and Euclidean coordinates. -/
def LocatedCore : Set (V × E) :=
  {a | a.1 ∈ core (model P n) (active P n b s) ∧ a.2 = P a.1}

theorem eventually_locatedCore_eq (x : ↥(Level (V := V) n b s 0)) :
    ∀ᶠ y : ↥(Level (V := V) n b s 0) in 𝓝 x,
      LocatedCore y.val n b s = LocatedCore x.val n b s := by
  have hc : Tendsto Subtype.val (𝓝 x) (𝓝 x.val) := continuous_subtype_val.continuousAt
  filter_upwards [hc.eventually (locally_constant_core x.val n b s)] with y h
  obtain ⟨he,hf⟩ := h y.property
  ext a
  change (_ ∈ core (model y.val n) (active y.val n b s) ∧ _) ↔
    (_ ∈ core (model x.val n) (active x.val n b s) ∧ _)
  rw [he]
  exact and_congr_right fun ha => by rw [hf _ ha]

theorem isClopen_locatedCore_fiber (K : Set (V × E)) :
    IsClopen {x : ↥(Level (V := V) n b s 0) | LocatedCore x.val n b s = K} := by
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (eventually_locatedCore_eq n b s x).mono fun _ he hy => hx (he.symm.trans hy)
  · apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (eventually_locatedCore_eq n b s x).mono fun _ he => he.trans hx

/-- Across an entire connected component, each rigid label stays at its
exact position, even for components admitting motions of other labels. -/
theorem locatedCore_eq_of_connectedComponent (x y : ↥(Level (V := V) n b s 0))
    (h : y ∈ connectedComponent x) :
    LocatedCore y.val n b s = LocatedCore x.val n b s :=
  isPreconnected_connectedComponent.subset_isClopen
    (isClopen_locatedCore_fiber n b s (LocatedCore x.val n b s))
    ⟨x,mem_connectedComponent,rfl⟩ h


end Separation.Geometry
end
