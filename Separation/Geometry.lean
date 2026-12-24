import Separation.Deletion
import Separation.Chain
import Separation.Opening

/-!
# Euclidean specialization of the deletion procedure

The finite row sets list both orientations of each undirected contact.
Pair rows and the gain parameter use **squared** distances.
This file connects the graph procedure with the quantitative contact
chain and proves that a locked terminal graph excludes any sufficiently
small perturbation increasing all contact distances simultaneously.
-/

noncomputable section
namespace Separation.Geometry
open Deletion
open scoped RealInnerProductSpace

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : V → E) (n : F → E) (S : State V F)

/-- Evaluation model for sites and inward facet normals. -/
def model : Model V E F where
  site i u := ⟪P i, u⟫
  wall f u := ⟪n f, u⟫
  site_zero := fun _ => inner_zero_right _
  wall_zero := fun _ => inner_zero_right _

/-- Relative velocity at an ordered pair. -/
def D (e : V × V) : (V → E) →L[ℝ] E :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E) e.1 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => E) e.2

/-- First variation of squared pair distance. -/
def A (e : V × V) : (V → E) →L[ℝ] ℝ :=
  (2 : ℝ) • (innerSL ℝ (P e.1 - P e.2)).comp (D e)

/-- Signed wall displacement. -/
def B (w : V × F) : (V → E) →L[ℝ] ℝ :=
  (innerSL ℝ (n w.2)).comp (ContinuousLinearMap.proj w.1)

@[simp] theorem D_apply (e : V × V) (v : V → E) :
    D e v = v e.1 - v e.2 := rfl

@[simp] theorem A_apply (e : V × V) (v : V → E) :
    A P e v = 2 * ⟪P e.1 - P e.2, v e.1 - v e.2⟫ := rfl

@[simp] theorem B_apply (w : V × F) (v : V → E) :
    B n w v = ⟪n w.2, v w.1⟫ := rfl

theorem row_eq (e : V × V) (v : V → E) :
    A P e v = 2 * row (model P n) v e.1 e.2 := by
  rw [A_apply, inner_sub_right, inner_sub_left, inner_sub_left]
  rfl

theorem pair_gain (e : V × V) (z : V → E) :
    ‖(P e.1 + z e.1) - (P e.2 + z e.2)‖ ^ 2 =
    ‖P e.1 - P e.2‖ ^ 2 + (A P e z + ‖D e z‖ ^ 2) := by
  rw [add_sub_add_comm, norm_add_sq_real, A_apply, D_apply, add_assoc]

variable [Fintype V] [Fintype F]

open Classical in
def pairs (S : State V F) : Finset (V × V) :=
  Finset.univ.filter (fun e => S.graph.Adj e.1 e.2)

open Classical in
def walls (S : State V F) : Finset (V × F) :=
  Finset.univ.filter (fun w => S.walls w.1 w.2)

omit [Fintype F] in
@[simp] theorem mem_pairs (e : V × V) :
    e ∈ pairs S ↔ S.graph.Adj e.1 e.2 := by
  classical
  simp [pairs]

@[simp] theorem mem_walls (w : V × F) :
    w ∈ walls S ↔ S.walls w.1 w.2 := by
  classical
  simp [walls]

theorem cone_iff (v : V → E) :
    Contact.Cone (A P) (B n) (pairs S) (walls S) v ↔
    Admissible (model P n) S v := by
  constructor
  · rintro ⟨hp, hw⟩
    constructor
    · intro i j hij
      have h := hp (i,j) ((mem_pairs S _).mpr hij)
      rw [row_eq P n] at h
      exact nonneg_of_mul_nonneg_right h (by norm_num)
    · intro i f hif
      exact hw (i,f) ((mem_walls S _).mpr hif)
  · rintro ⟨hp,hw⟩
    constructor
    · intro e he
      rw [row_eq P n]
      exact mul_nonneg (by norm_num) (hp _ _ ((mem_pairs S _).mp he))
    · intro w hw'
      exact hw _ _ ((mem_walls S _).mp hw')

theorem forced_iff (e : V × V) :
    (∀ v, Contact.Cone (A P) (B n) (pairs S) (walls S) v → A P e v = 0) ↔
    Forced (model P n) S e.1 e.2 := by
  simp only [cone_iff P n S, row_eq P n, Forced]
  simp

theorem pair_update (e : V × V) :
    e ∈ pairs (step (model P n) S) ↔
    e ∈ pairs S ∧ ∀ v, Contact.Cone (A P) (B n) (pairs S) (walls S) v → D e v = 0 := by
  simp only [mem_pairs, cone_iff, D_apply, sub_eq_zero]
  rfl

theorem wall_update (w : V × F) :
    w ∈ walls (step (model P n) S) ↔
    w ∈ walls S ∧ ∀ v, Contact.Cone (A P) (B n) (pairs S) (walls S) v → B n w v = 0 := by
  simp only [mem_walls, cone_iff]
  rfl


private theorem chain_from
    (ho : OpenStop (model P n) (iterate (model P n) S (depth (model P n) S)))
    (j k : ℕ) (he : j + k = depth (model P n) S) :
    Contact.Chain (A P) D (B n) (pairs (iterate (model P n) S j))
      (walls (iterate (model P n) S j)) k := by
  induction k generalizing j with
  | zero =>
    rw [Nat.add_zero] at he
    subst j
    apply Contact.Chain.last
    intro e he' h
    exact ho _ _ ((mem_pairs _ _).mp he') ((forced_iff P n _ e).mp h)
  | succ k ih =>
    have hl : j < depth (model P n) S := by omega
    obtain ⟨a,b,hg,hf⟩ := forced_before_depth (model P n) S hl
    exact Contact.Chain.next
      ⟨(a,b),(mem_pairs _ _).mpr hg,(forced_iff P n _ _).mpr hf⟩
      (pair_update P n _) (wall_update P n _) (ih (j+1) (by omega))

/-- Starting at the geometric graph, package the *actual* iterates of
deletion into the finite-row trace, with the first terminal index. -/
theorem chain_of_openStop
    (ho : OpenStop (model P n) (iterate (model P n) S (depth (model P n) S))) :
    Contact.Chain (A P) D (B n) (pairs S) (walls S) (depth (model P n) S) :=
  chain_from P n S ho 0 _ (zero_add _)

/-- The graph with no rigid core admits a trace of bounded depth. -/
theorem chain_of_empty_core (he : core (model P n) S = ∅) :
    ∃ k ≤ Nat.card V - count S, Contact.Chain (A P) D (B n) (pairs S) (walls S) k :=
  ⟨_,depth_bound (model P n) S,
    chain_of_openStop P n S ((openStop_iff_core_empty (model P n) S).mpr he)⟩

omit [Fintype F] in
/-- Exact conversion for any list of pair constraints. The gain is measured
in squared Euclidean distance. Wall rows are required to be nonnegative. -/
theorem feasible_iff (T : Finset (V × V)) (U : Finset (V × F)) (z : V → E) (h : ℝ) :
    Contact.Feasible (A P) D (B n) T U z h ↔
      (∀ e ∈ T, ‖P e.1 - P e.2‖ ^ 2 + h ≤
        ‖(P e.1 + z e.1) - (P e.2 + z e.2)‖ ^ 2) ∧
      (∀ w ∈ U, 0 ≤ ⟪n w.2, z w.1⟫) := by
  simp only [Contact.Feasible, pair_gain P, add_le_add_iff_left, B_apply]

/-- Common threshold version for an active graph with baseline squared
distance s. The inactive pair and wall inequalities are not part of T,U. -/
theorem active_feasible_iff (s : ℝ) (hs : ∀ i j, S.graph.Adj i j → ‖P i - P j‖ ^ 2 = s)
    (z : V → E) (h : ℝ) :
    Contact.Feasible (A P) D (B n) (pairs S) (walls S) z h ↔
      (∀ i j, S.graph.Adj i j → s + h ≤ ‖(P i + z i) - (P j + z j)‖ ^ 2) ∧
      (∀ i f, S.walls i f → 0 ≤ ⟪n f, z i⟫) := by
  rw [feasible_iff]
  constructor
  · rintro ⟨hp,hw⟩
    constructor
    · intro i j he
      rw [← hs i j he]
      exact hp (i,j) ((mem_pairs S _).mpr he)
    · intro i f he
      exact hw (i,f) ((mem_walls S _).mpr he)
  · rintro ⟨hp,hw⟩
    constructor
    · intro e he
      have hj := (mem_pairs S e).mp he
      rw [hs _ _ hj]
      exact hp _ _ hj
    · intro w hw'
      exact hw _ _ ((mem_walls S _).mp hw')


omit [Fintype V] in
/-- A displacement that freezes both endpoints relatively has zero axial row. -/
theorem compatible (e : V × V) (v : V → E) (h : D e v = 0) : A P e v = 0 := by
  rw [A_apply, show v e.1 - v e.2 = 0 from h, inner_zero_right, mul_zero]

theorem residual_feasible (z : V → E) (h : ℝ)
    (hf : Contact.Feasible (A P) D (B n) (pairs S) (walls S) z h) (j : ℕ) :
    Contact.Feasible (A P) D (B n) (pairs (iterate (model P n) S j))
      (walls (iterate (model P n) S j)) z h := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [iterate_succ]
    exact ⟨fun e he => ih.1 e ((pair_update P n _ e).mp he).1,
      fun w hw => ih.2 w ((wall_update P n _ w).mp hw).1⟩

variable [FiniteDimensional ℝ E]

/-- At a locked stage all endpoints are locally fixed, even without
any strictly positive gain. Use the largest relative displacement as
the scale in the quadratic Hoffman estimate, so R ≤ C R² forces R = 0. -/
theorem locked_rigid (hl : Locked (model P n) S) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : V → E, ‖z‖ < r →
      Contact.Feasible (A P) D (B n) (pairs S) (walls S) z 0 →
      ∀ i ∈ endpoints S, z i = 0 := by
  have hT : ∀ e ∈ pairs S, ∀ v, Contact.Cone (A P) (B n) (pairs S) (walls S) v →
      D e v = 0 := by
    intro e he v hv
    exact sub_eq_zero.mpr (hl _ _ ((mem_pairs S e).mp he) v ((cone_iff P n S v).mp hv))
  obtain ⟨C,hC,hb⟩ := Contact.step_bound hT
  refine ⟨1 / (2 * C), by positivity, ?_⟩
  intro z hz hf i hi
  obtain ⟨j,hij⟩ := hi
  have hn : (pairs S).Nonempty := ⟨(i,j), (mem_pairs S _).mpr hij⟩
  obtain ⟨e,he,hm⟩ := (pairs S).exists_max_image (fun w => ‖D w z‖) hn
  have hbound := hb e he z 0 _ le_rfl hf hm
  have hs : C * ‖D e z‖ < 1 := by
    have h1 := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hz
    have h2 : ‖D e z‖ ≤ 2 * ‖z‖ := by
      rw [D_apply,two_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (norm_le_pi_norm z e.1) (norm_le_pi_norm z e.2))
    nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
  have hzero : ‖D e z‖ = 0 := by
    by_contra h
    nlinarith [mul_lt_mul_of_pos_right hs (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h))]
  have hc : Contact.Cone (A P) (B n) (pairs S) (walls S) z := by
    refine ⟨?_,hf.2⟩
    intro f hmem
    have hd : D f z = 0 := norm_eq_zero.mp (le_antisymm ((hm f hmem).trans hzero.le)
      (norm_nonneg _))
    exact (compatible P f z hd).symm.le
  exact locked_stationary (model P n) S hl z ((cone_iff P n S z).mp hc) ⟨j,hij⟩


/-- Every site of the rigid core remains fixed throughout a neighborhood
of the base configuration at the original threshold. -/
theorem core_fixed :
    ∃ r : ℝ, 0 < r ∧ ∀ z : V → E, ‖z‖ < r →
      Contact.Feasible (A P) D (B n) (pairs S) (walls S) z 0 →
      ∀ i ∈ core (model P n) S, z i = 0 := by
  rcases terminal_depth (model P n) S with ho | hl
  · refine ⟨1,one_pos,?_⟩
    rw [(openStop_iff_core_empty (model P n) S).mp ho]
    exact fun _ _ _ _ hm => False.elim hm
  obtain ⟨r,hr,hu⟩ := locked_rigid P n _ hl
  refine ⟨r,hr,?_⟩
  rintro z hz hf i ⟨j,hij⟩
  exact hu z hz (residual_feasible P n S z 0 hf _) i ⟨j,hij.1⟩

theorem nonempty_core_no_gain (hne : core (model P n) S ≠ ∅) :
    ∃ r : ℝ, 0 < r ∧ ∀ (z : V → E) (h : ℝ), ‖z‖ < r → 0 < h →
      ¬ Contact.Feasible (A P) D (B n) (pairs S) (walls S) z h := by
  obtain ⟨r,hr,hu⟩ := core_fixed P n S
  refine ⟨r,hr,?_⟩
  intro z h hz hh hf
  have hf0 : Contact.Feasible (A P) D (B n) (pairs S) (walls S) z 0 :=
    ⟨fun e he => hh.le.trans (hf.1 e he),hf.2⟩
  obtain ⟨i,j,hij⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hi := hu z hz hf0 i ⟨j,hij⟩
  have hj := hu z hz hf0 j ⟨i,hij.symm⟩
  have hd : D (i,j) z = 0 := sub_eq_zero.mpr (hi.trans hj.symm)
  have ht := (residual_feasible P n S z h hf (depth (model P n) S + 1)).1
    (i,j) ((mem_pairs _ _).mpr hij)
  rw [compatible P (i,j) z hd,hd,norm_zero] at ht
  linarith

theorem exactOrder_of_empty_core (hs : (pairs S).Nonempty) (he : core (model P n) S = ∅) :
    Contact.ExactOrder (A P) D (B n) (pairs S) (walls S) (depth (model P n) S) :=
  (chain_of_openStop P n S ((openStop_iff_core_empty (model P n) S).mpr he)).exactOrder
    hs (compatible P)

section Chart
omit [FiniteDimensional ℝ E]
variable (b : F → ℝ) (s : ℝ)

/-- The full system of affine walls and pair inequalities at squared
threshold s + h. The inward normal convention is ⟪n f, x i⟫ ≥ b f. -/
def RealFeas (x : V → E) (h : ℝ) : Prop :=
  (∀ i j, i ≠ j → s + h ≤ ‖x i - x j‖ ^ 2) ∧ ∀ i f, b f ≤ ⟪n f, x i⟫

/-- Active graph and wall incidences at the base threshold. -/
def active : State V F where
  graph := {
    Adj := fun i j => i ≠ j ∧ ‖P i - P j‖ ^ 2 = s
    symm := fun i j h => ⟨Ne.symm h.1, by rw [norm_sub_rev, h.2]⟩
    loopless := fun _ h => h.1 rfl }
  walls i f := ⟪n f, P i⟫ = b f


/-- The active constraints follow from full feasibility at any scale. -/
theorem active_of_real {z : V → E} {h : ℝ} (hr : RealFeas n b s (P + z) h) :
    Contact.Feasible (A P) D (B n) (pairs (active P n b s)) (walls (active P n b s)) z h := by
  rw [active_feasible_iff P n (active P n b s) s (fun _ _ he => he.2)]
  constructor
  · exact fun i j he => hr.1 i j he.1
  · intro i f he
    have hw := hr.2 i f
    change ⟪n f, P i⟫ = b f at he
    rw [Pi.add_apply, inner_add_right, he] at hw
    linarith [hw]

open Filter Topology

/-- A uniform neighborhood preserves every inactive constraint. -/
theorem local_chart (hp : RealFeas n b s P 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : V → E) (h : ℝ), ‖z‖ < δ → 0 ≤ h → h < δ →
      (Contact.Feasible (A P) D (B n) (pairs (active P n b s))
        (walls (active P n b s)) z h ↔ RealFeas n b s (P + z) h) := by
  have ep : ∀ᶠ w : (V → E) × ℝ in 𝓝 0, ∀ i j, i ≠ j → ‖P i - P j‖ ^ 2 ≠ s →
      s + w.2 ≤ ‖(P i + w.1 i) - (P j + w.1 j)‖ ^ 2 := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases hij : i = j
    · exact Eventually.of_forall (fun _ he => (he hij).elim)
    by_cases he : ‖P i - P j‖ ^ 2 = s
    · exact Eventually.of_forall (fun _ _ hne => (hne he).elim)
    have h1 : Continuous (fun w : (V → E) × ℝ => s + w.2) := continuous_const.add continuous_snd
    have h2 : Continuous (fun w : (V → E) × ℝ => ‖(P i + w.1 i) - (P j + w.1 j)‖ ^ 2) :=
      ((continuous_const.add ((continuous_apply i).comp continuous_fst)).sub
        (continuous_const.add ((continuous_apply j).comp continuous_fst))).norm.pow 2
    have hlt : s < ‖P i - P j‖ ^ 2 :=
      lt_of_le_of_ne (by simpa using hp.1 i j hij) (Ne.symm he)
    exact (h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hlt)).mono
      (fun _ hw _ _ => hw.le)
  have ew : ∀ᶠ w : (V → E) × ℝ in 𝓝 0, ∀ i f, ⟪n f, P i⟫ ≠ b f →
      b f ≤ ⟪n f, P i + w.1 i⟫ := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun f => ?_))
    by_cases he : ⟪n f, P i⟫ = b f
    · exact Eventually.of_forall (fun _ hne => (hne he).elim)
    have h1 : Continuous (fun _ : (V → E) × ℝ => b f) := continuous_const
    have h2 : Continuous (fun w : (V → E) × ℝ => ⟪n f, P i + w.1 i⟫) :=
      continuous_const.inner (continuous_const.add ((continuous_apply i).comp continuous_fst))
    have hlt := lt_of_le_of_ne (hp.2 i f) (Ne.symm he)
    exact (h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hlt)).mono
      (fun _ hw _ => hw.le)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (ep.and ew)
  refine ⟨δ,hδ,?_⟩
  intro z h hz hh hd
  refine ⟨?_, active_of_real P n b s⟩
  intro hf
  have hm : (z,h) ∈ Metric.ball (0 : (V → E) × ℝ) δ := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
    exact ⟨hz, by simpa [Real.norm_eq_abs,abs_of_nonneg hh] using hd⟩
  obtain ⟨hu,hv⟩ := hball hm
  rw [active_feasible_iff P n (active P n b s) s (fun _ _ he => he.2)] at hf
  constructor
  · intro i j hij
    by_cases he : ‖P i - P j‖ ^ 2 = s
    · exact hf.1 i j ⟨hij,he⟩
    exact hu i j hij he
  · intro i f
    by_cases he : ⟪n f, P i⟫ = b f
    · rw [Pi.add_apply,inner_add_right,he]
      exact le_add_of_nonneg_right (hf.2 i f he)
    exact hv i f he

end Chart


section Result
variable (b : F → ℝ) (s : ℝ)

/-- At every sufficiently small radius, one can achieve a definite
power-law improvement of the full separation threshold. -/
def Opens (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    ∃ z : V → E, ‖z‖ ≤ r ∧ RealFeas n b s (P + z) (c*r^(2^k : ℕ))

/-- Two-sided opening order for the original Euclidean constraints. -/
def RealExactOrder (k : ℕ) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ∀ (z : V → E) (h : ℝ), ‖z‖ ≤ 1 → 0 ≤ h →
    RealFeas n b s (P + z) h → h ≤ C * ‖z‖^(2^k : ℕ)) ∧ Opens P n b s k

omit [FiniteDimensional ℝ E] in
theorem opens_of_empty_core (hp : RealFeas n b s P 0)
    (he : core (model P n) (active P n b s) = ∅) :
    Opens P n b s (depth (model P n) (active P n b s)) := by
  obtain ⟨ε,hε,ht⟩ := local_chart P n b s hp
  have ch := chain_of_openStop P n (active P n b s) ((openStop_iff_core_empty _ _).mpr he)
  obtain ⟨c,hc,δ,hδ,ho⟩ := (ch.witness (compatible P)).opens
  refine ⟨c,hc,min δ (min ε (min 1 (ε/c))), by positivity, ?_⟩
  intro r hr hd
  simp only [lt_min_iff] at hd
  obtain ⟨z,hz,hu,hv⟩ := ho r hr hd.1
  refine ⟨z,hz,(ht z _ (hz.trans_lt hd.2.1) (by positivity) ?_).mp ⟨hu,hv⟩⟩
  rw [mul_comm, ← lt_div_iff₀ hc]
  exact (pow_le_of_le_one hr.le hd.2.2.1.le (by positivity)).trans_lt hd.2.2.2

/-- An empty core at a contact level gives the exact opening order of
the full problem. At a strict sublevel with no active pair the upper
bound need not hold, hence the nonempty contact hypothesis. -/
theorem real_exact_order (hp : RealFeas n b s P 0)
    (hs : (pairs (active P n b s)).Nonempty)
    (he : core (model P n) (active P n b s) = ∅) :
    RealExactOrder P n b s (depth (model P n) (active P n b s)) := by
  obtain ⟨C,hC,hu⟩ := (exactOrder_of_empty_core P n _ hs he).1
  exact ⟨⟨C,hC,fun z h hz hh hf => hu z h hz hh (active_of_real P n b s hf)⟩,
    opens_of_empty_core P n b s hp he⟩

/-- A weak local maximum of separation forbids arbitrarily small
positive gains. Other motions at the same level may remain possible. -/
def NoGain : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ (z : V → E) (h : ℝ), ‖z‖ < r → 0 < h →
    ¬ RealFeas n b s (P + z) h

theorem no_gain_iff_core_nonempty (hp : RealFeas n b s P 0) :
    NoGain P n b s ↔ core (model P n) (active P n b s) ≠ ∅ := by
  constructor
  · rintro ⟨R,hR,hu⟩ he
    obtain ⟨c,hc,δ,hδ,ho⟩ := opens_of_empty_core P n b s hp he
    obtain ⟨r,hr,hd⟩ := exists_between (lt_min hR hδ)
    obtain ⟨z,hz,hf⟩ := ho r hr (lt_min_iff.mp hd).2
    exact hu z _ (hz.trans_lt (lt_min_iff.mp hd).1) (by positivity) hf
  · intro hne
    obtain ⟨r,hr,hu⟩ := nonempty_core_no_gain P n _ hne
    exact ⟨r,hr,fun z h hz hh hf => hu z h hz hh (active_of_real P n b s hf)⟩

end Result

end Separation.Geometry
end

