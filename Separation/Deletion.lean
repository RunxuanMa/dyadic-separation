import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The contact deletion in the separation problem

A state consists of a simple graph on labelled sites and the remaining wall
incidences. For a position x_i the evaluation P.site i u represents x_i · u.
P.wall f u represents the inward normal of face f evaluated on u.
The geometric rows use their signs, so division by a positive distance is
unnecessary. No dimension, rank, or independence assumption is needed.

The edge and wall tests below quantify over all admissible velocities.
This is the mathematical iteration; an implementation of linear feasibility
or the analytic estimates for higher-order motion are separate questions.
-/

namespace Separation.Deletion
open SimpleGraph

variable {V E F : Type*}

/-- Current pair and wall constraints. -/
structure State (V F : Type*) where
  graph : SimpleGraph V
  walls : V → F → Prop

/-- Projection evaluations. The proofs need only their values at zero. -/
structure Model (V E F : Type*) [Zero E] where
  site : V → E → ℝ
  wall : F → E → ℝ
  site_zero : ∀ i, site i 0 = 0
  wall_zero : ∀ f, wall f 0 = 0

variable [Zero E] (P : Model V E F) (S : State V F)

/-- The contact expression (x_i-x_j)·(v_i-v_j) in evaluation form. -/
noncomputable def row (v : V → E) (i j : V) : ℝ :=
  (P.site i (v i) - P.site j (v i)) - (P.site i (v j) - P.site j (v j))

theorem row_symm (v : V → E) (i j : V) : row P v i j = row P v j i := by
  unfold row
  linarith

theorem row_eq_zero (v : V → E) {i j : V} (h : v i = v j) :
    row P v i j = 0 := by
  simp [row, h]

/-- The residual velocity cone. -/
def Admissible (v : V → E) : Prop :=
  (∀ i j, S.graph.Adj i j → 0 ≤ row P v i j) ∧
  (∀ i f, S.walls i f → 0 ≤ P.wall f (v i))

/-- The scalar contact derivative is forced to vanish. -/
def Forced (i j : V) : Prop :=
  ∀ v, Admissible P S v → row P v i j = 0

/-- All relative velocities vanish, a stronger condition than Forced. -/
def Retained (i j : V) : Prop :=
  ∀ v, Admissible P S v → v i = v j

theorem retained_forced {i j : V} (h : Retained P S i j) : Forced P S i j :=
  fun v hv => row_eq_zero P v (h v hv)

/-- One deletion. The wall test and the relative-velocity test use the
same original cone, before either set of rows is reduced. -/
def step : State V F where
  graph := {
    Adj := fun i j => S.graph.Adj i j ∧ Retained P S i j
    symm := fun _ _ h => ⟨h.1.symm, fun v hv => (h.2 v hv).symm⟩
    loopless := fun _ h => h.1.ne rfl }
  walls := fun i f => S.walls i f ∧ ∀ v, Admissible P S v → P.wall f (v i) = 0

theorem step_le : (step P S).graph ≤ S.graph := fun _ _ h => h.1

/-- No scalar contact is forced. This includes the empty edge set. -/
def OpenStop : Prop := ∀ i j, S.graph.Adj i j → ¬ Forced P S i j

/-- No edge can be removed by the relative-velocity test. -/
def Locked : Prop := ∀ i j, S.graph.Adj i j → Retained P S i j

def Terminal : Prop := OpenStop P S ∨ Locked P S

theorem openStop_no_edges (hs : OpenStop P S) {i j : V} :
    ¬ (step P S).graph.Adj i j :=
  fun h => hs i j h.1 (retained_forced P S h.2)

/-- Every retained path has identical velocities at both ends for every
velocity allowed at the beginning of this step. -/
theorem retained_path {i j : V} (h : (step P S).graph.Reachable i j) :
    Retained P S i j := by
  intro v hv
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons ha _ ih => exact (ha.2 v hv).trans ih

theorem step_refines {i j : V} (h : (step P S).graph.Reachable i j) :
    S.graph.Reachable i j :=
  h.mono (step_le P S)

theorem strict_split (h : ¬ Locked P S) :
    ∃ i j, S.graph.Adj i j ∧ ¬ (step P S).graph.Reachable i j := by
  by_contra hnone
  apply h
  intro i j hij
  apply retained_path P S
  by_contra hn
  exact hnone ⟨i,j,hij,hn⟩

/-- The actual number of connected components, counting isolated sites. -/
noncomputable def count (S : State V F) : ℕ := Nat.card S.graph.ConnectedComponent

theorem mk_onto : Function.Surjective S.graph.connectedComponentMk := by
  intro c
  induction c using ConnectedComponent.ind with
  | _ i => exact ⟨i, rfl⟩

variable [Finite V]

theorem count_le : count S ≤ Nat.card V :=
  Nat.card_le_card_of_surjective _ (mk_onto S)

theorem count_pos [Nonempty V] : 0 < count S := by
  obtain ⟨i⟩ := ‹Nonempty V›
  letI : Nonempty S.graph.ConnectedComponent := ⟨S.graph.connectedComponentMk i⟩
  letI : Finite S.graph.ConnectedComponent := Finite.of_surjective _ (mk_onto S)
  exact Nat.card_pos

theorem count_lt (h : ¬ Locked P S) : count S < count (step P S) := by
  let T := step P S
  let π : T.graph.ConnectedComponent → S.graph.ConnectedComponent :=
    ConnectedComponent.map (SimpleGraph.Hom.ofLE (step_le P S))
  have onto : Function.Surjective π := by
    intro c
    induction c using ConnectedComponent.ind with
    | _ i => exact ⟨T.graph.connectedComponentMk i, rfl⟩
  have collapse : ¬ Function.Injective π := by
    obtain ⟨i,j,he,hs⟩ := strict_split P S h
    intro hinj
    apply hs
    apply ConnectedComponent.exact
    apply hinj
    exact ConnectedComponent.sound he.reachable
  letI : Finite S.graph.ConnectedComponent := Finite.of_surjective _ (mk_onto S)
  letI : Finite T.graph.ConnectedComponent := Finite.of_surjective _ (mk_onto T)
  letI := Fintype.ofFinite S.graph.ConnectedComponent
  letI := Fintype.ofFinite T.graph.ConnectedComponent
  change Nat.card S.graph.ConnectedComponent < Nat.card T.graph.ConnectedComponent
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective π onto collapse


/-- Iteration, with no assumption on how it behaves beyond the first stop. -/
def iterate : ℕ → State V F
  | 0 => S
  | j+1 => step P (iterate j)

omit [Finite V] in
@[simp] theorem iterate_zero : iterate P S 0 = S := rfl

omit [Finite V] in
theorem iterate_succ (j : ℕ) : iterate P S (j+1) = step P (iterate P S j) := rfl

theorem count_growth (j : ℕ)
    (h : ∀ r, r < j → ¬ Terminal P (iterate P S r)) :
    count S + j ≤ count (iterate P S j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    have h₁ := count_lt P (iterate P S j)
      (fun h' => h j (Nat.lt_succ_self j) (.inr h'))
    rw [iterate_succ]
    omega

theorem exists_terminal :
    ∃ j : ℕ, Terminal P (iterate P S j) := by
  by_contra hn
  have h := count_growth P S (Nat.card V + 1)
    (fun r _ ht => hn ⟨r, ht⟩)
  have hb := count_le (iterate P S (Nat.card V + 1))
  omega

open Classical in
/-- The first stage with no forced row, or with a locked pair graph. -/
noncomputable def depth : ℕ := Nat.find (exists_terminal P S)

theorem terminal_depth : Terminal P (iterate P S (depth P S)) := by
  classical
  exact Nat.find_spec (exists_terminal P S)

theorem before_depth {j : ℕ} (hj : j < depth P S) : ¬ Terminal P (iterate P S j) := by
  classical
  exact Nat.find_min (exists_terminal P S) hj

theorem depth_add_count : count S + depth P S ≤ Nat.card V :=
  (count_growth P S _ (fun _ hj => before_depth P S hj)).trans (count_le _)

theorem depth_bound : depth P S ≤ Nat.card V - count S := by
  have := depth_add_count P S
  omega

theorem depth_le_card_sub_one : depth P S ≤ Nat.card V - 1 := by
  have h := depth_add_count P S
  cases isEmpty_or_nonempty V with
  | inl hemp =>
    have : Nat.card V = 0 := Nat.card_eq_zero.mpr (.inl hemp)
    omega
  | inr hne =>
    have h' := count_pos S
    omega

/-- Before the first stop, an edge with forced scalar derivative exists. -/
theorem forced_before_depth {j : ℕ} (hj : j < depth P S) :
    ∃ i l, (iterate P S j).graph.Adj i l ∧ Forced P (iterate P S j) i l := by
  by_contra hn
  exact before_depth P S hj (.inl (fun i l he hf => hn ⟨i, l, he, hf⟩))


/-- The labels of the nontrivial components. -/
def endpoints (S : State V F) : Set V := {i | ∃ j, S.graph.Adj i j}

/-- At a locked state even a common translation of a nontrivial connected
component must vanish. We test a single vertex extremal in that direction. -/
theorem locked_stationary (h : Locked P S) (v : V → E) (hv : Admissible P S v)
    {i : V} (hi : i ∈ endpoints S) : v i = 0 := by
  classical
  letI := Fintype.ofFinite V
  let s := Finset.univ.filter (fun j => j ∈ endpoints S ∧ v j = v i)
  have mem (j : V) : j ∈ s ↔ j ∈ endpoints S ∧ v j = v i := by
    simp [s]
  have hs : s.Nonempty := ⟨i, (mem i).mpr ⟨hi, rfl⟩⟩
  obtain ⟨k, hk, hmax⟩ := s.exists_max_image (fun j => P.site j (v i)) hs
  obtain ⟨hkedge, hki⟩ := (mem k).mp hk
  let w : V → E := fun j => if j = k then v i else 0
  have hwk : w k = v i := if_pos rfl
  have hwo (j : V) (hj : j ≠ k) : w j = 0 := if_neg hj
  have hjrow (j : V) (hj : S.graph.Adj k j) : 0 ≤ row P w k j := by
    have hjmem : j ∈ s := (mem j).mpr
      ⟨⟨k,hj.symm⟩, (h k j hj v hv).symm.trans hki⟩
    have hjmax : P.site j (v i) ≤ P.site k (v i) := hmax j hjmem
    rw [row, hwk, hwo j hj.ne.symm, P.site_zero, P.site_zero]
    linarith
  have hw : Admissible P S w := by
    constructor
    · intro a b hab
      by_cases ha : a = k
      · subst a
        exact hjrow b hab
      by_cases hb : b = k
      · subst b
        rw [row_symm]
        exact hjrow a hab.symm
      exact (row_eq_zero P w ((hwo a ha).trans (hwo b hb).symm)).ge
    · intro a f haf
      by_cases ha : a = k
      · subst a
        rw [hwk, ← hki]
        exact hv.2 k f haf
      rw [hwo a ha, P.wall_zero]
  obtain ⟨l, hl⟩ := hkedge
  exact hwk.symm.trans ((h k l hl w hw).trans (hwo l hl.ne.symm))


section Core
omit [Finite V]

/-- Wall and pair constraints for just the labels in I. Outside velocities
are free variables, with no cross-boundary pair rows imposed. -/
def AdmissibleOn (I : Set V) (v : V → E) : Prop :=
  (∀ i ∈ I, ∀ j ∈ I, S.graph.Adj i j → 0 ≤ row P v i j) ∧
  (∀ i ∈ I, ∀ f, S.walls i f → 0 ≤ P.wall f (v i))

/-- The zero-cone test on an induced subconfiguration. We allow the empty
set so that arbitrary unions, including the empty union, make sense. -/
def Rigid (I : Set V) : Prop :=
  ∀ v, AdmissibleOn P S I v → ∀ i ∈ I, v i = 0

/-- In a full dimensional domain there is a nonzero inward velocity at
each site, ignoring pair rows. Needed only to exclude singleton locks. -/
def Inward : Prop :=
  ∀ i, ∃ u : E, u ≠ 0 ∧ ∀ f, S.walls i f → 0 ≤ P.wall f u

theorem restrict_velocity {I : Set V} {v : V → E} (h : Admissible P S v) :
    AdmissibleOn P S I v :=
  ⟨fun i _ j _ => h.1 i j, fun i _ => h.2 i⟩

theorem rigid_empty : Rigid P S ∅ := by
  intro _ _ i hi
  exact False.elim hi

theorem rigid_union {I J : Set V} (hI : Rigid P S I) (hJ : Rigid P S J) :
    Rigid P S (I ∪ J) := by
  intro v hv i hi
  rcases hi with h | h
  · exact hI v ⟨fun a ha b hb => hv.1 a (.inl ha) b (.inl hb),
      fun a ha => hv.2 a (.inl ha)⟩ i h
  · exact hJ v ⟨fun a ha b hb => hv.1 a (.inr ha) b (.inr hb),
      fun a ha => hv.2 a (.inr ha)⟩ i h

theorem inward_step (h : Inward P S) : Inward P (step P S) := by
  intro i
  obtain ⟨u, hu, hw⟩ := h i
  exact ⟨u,hu,fun f hf => hw f hf.1⟩

/-- Without incident pair rows, a nonzero inward velocity at a single
label witnesses nonrigidity of any induced family containing it. -/
theorem rigid_incident (hin : Inward P S) {I : Set V} (hI : Rigid P S I)
    {i : V} (hi : i ∈ I) : ∃ j ∈ I, S.graph.Adj i j := by
  classical
  by_contra hn
  obtain ⟨u, hu, hw⟩ := hin i
  let v : V → E := fun j => if j = i then u else 0
  have hvi : v i = u := if_pos rfl
  have hvo (j : V) (hj : j ≠ i) : v j = 0 := if_neg hj
  have hv : AdmissibleOn P S I v := by
    constructor
    · intro a ha b hb hab
      have hai : a ≠ i := by
        intro he
        subst a
        exact hn ⟨b,hb,hab⟩
      have hbi : b ≠ i := by
        intro he
        subst b
        exact hn ⟨a,ha,hab.symm⟩
      exact (row_eq_zero P v ((hvo a hai).trans (hvo b hbi).symm)).ge
    · intro a _ f haf
      by_cases hai : a = i
      · subst a
        rw [hvi]
        exact hw f haf
      rw [hvo a hai, P.wall_zero]
  exact hu (hvi.symm.trans (hI v hv i hi))

theorem rigid_pair_survives {I : Set V} (hI : Rigid P S I)
    {i j : V} (hi : i ∈ I) (hj : j ∈ I) (hij : S.graph.Adj i j) :
    (step P S).graph.Adj i j := by
  refine ⟨hij, ?_⟩
  intro v hv
  have h := hI v (restrict_velocity P S hv)
  exact (h i hi).trans (h j hj).symm

theorem rigid_wall_survives {I : Set V} (hI : Rigid P S I)
    {i : V} (hi : i ∈ I) {f : F} (hw : S.walls i f) :
    (step P S).walls i f := by
  refine ⟨hw, ?_⟩
  intro v hv
  rw [hI v (restrict_velocity P S hv) i hi, P.wall_zero]

theorem rigid_step_iff (I : Set V) : Rigid P (step P S) I ↔ Rigid P S I := by
  constructor
  · intro h v hv
    exact h v ⟨fun a ha b hb he => hv.1 a ha b hb he.1,
      fun a ha f hw => hv.2 a ha f hw.1⟩
  · intro h v hv
    exact h v ⟨fun a ha b hb he =>
      hv.1 a ha b hb (rigid_pair_survives P S h ha hb he),
      fun a ha f hw => hv.2 a ha f (rigid_wall_survives P S h ha hw)⟩

theorem rigid_iterate_iff (I : Set V) (j : ℕ) :
    Rigid P (iterate P S j) I ↔ Rigid P S I := by
  induction j with
  | zero => rfl
  | succ j ih => exact (rigid_step_iff P (iterate P S j) I).trans ih

theorem inward_iterate (hin : Inward P S) (j : ℕ) :
    Inward P (iterate P S j) := by
  induction j with
  | zero => exact hin
  | succ j ih => exact inward_step P _ ih

theorem rigid_subset_next_endpoints (hin : Inward P S) {I : Set V}
    (h : Rigid P S I) : I ⊆ endpoints (step P S) := by
  intro i hi
  obtain ⟨j,hj,he⟩ := rigid_incident P S hin h hi
  exact ⟨j, rigid_pair_survives P S h hi hj he⟩

end Core


/-- Extend by zero on isolated vertices to obtain the terminal induced
rigidity assertion from the full-cone stationary assertion. -/
theorem locked_rigid (h : Locked P S) : Rigid P S (endpoints S) := by
  classical
  intro v hv i hi
  let w : V → E := fun j => if j ∈ endpoints S then v j else 0
  have he (j : V) (hj : j ∈ endpoints S) : w j = v j := if_pos hj
  have hw : Admissible P S w := by
    constructor
    · intro a b hab
      have ha : a ∈ endpoints S := ⟨b,hab⟩
      have hb : b ∈ endpoints S := ⟨a,hab.symm⟩
      rw [row, he a ha, he b hb]
      exact hv.1 a ha b hb hab
    · intro a f haf
      by_cases ha : a ∈ endpoints S
      · rw [he a ha]
        exact hv.2 a ha f haf
      · have hz : w a = 0 := if_neg ha
        rw [hz, P.wall_zero]
  exact (he i hi).symm.trans (locked_stationary P S h w hw hi)

theorem terminal_next_rigid (ht : Terminal P S) : Rigid P S (endpoints (step P S)) := by
  rcases ht with ho | hl
  · intro _ _ i hi
    obtain ⟨j,he⟩ := hi
    exact (openStop_no_edges P S ho he).elim
  · have heq : endpoints (step P S) = endpoints S := by
      ext i
      constructor
      · rintro ⟨j,h⟩
        exact ⟨j,h.1⟩
      · rintro ⟨j,h⟩
        exact ⟨j,h,hl i j h⟩
    rw [heq]
    exact locked_rigid P S hl

/-- Endpoints of all locked pairs, empty at an open stop. -/
noncomputable def core : Set V := endpoints (step P (iterate P S (depth P S)))

theorem core_rigid : Rigid P S (core P S) :=
  (rigid_iterate_iff P S _ (depth P S)).mp (terminal_next_rigid P _ (terminal_depth P S))

theorem core_greatest (hin : Inward P S) {I : Set V} (h : Rigid P S I) :
    I ⊆ core P S :=
  rigid_subset_next_endpoints P _ (inward_iterate P S hin (depth P S))
    ((rigid_iterate_iff P S I _).mpr h)

theorem openStop_iff_core_empty :
    OpenStop P (iterate P S (depth P S)) ↔ core P S = ∅ := by
  constructor
  · intro hop
    apply Set.eq_empty_of_forall_notMem
    rintro i ⟨j,he⟩
    exact openStop_no_edges P _ hop he
  · intro he
    rcases terminal_depth P S with h | h
    · exact h
    intro i j hij _
    have hi : i ∈ core P S := ⟨j,hij,h _ _ hij⟩
    rw [he] at hi
    exact hi

end Separation.Deletion

