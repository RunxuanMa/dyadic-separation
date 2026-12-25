import Separation.SquareBranch
import Separation.SquareLinear
import Separation.SquareGrowth

/-!
# Transfer from the square atlas to contact deletion

Paper I supplies the global comparisons. We take the winning chart on a
punctured right interval as input. Its value at the base point is the
continuous extension from the right, even when the maximum jumps there.
The predicate below contains neither a rate estimate nor a depth bound.
-/
noncomputable section
namespace Separation.Square
open Geometry Filter Topology

variable {n : ℕ} {s : ℝ} {P : ℝ → Fin n → Plane}

def RightOptimal (s : ℝ) (P : ℝ → Fin n → Plane) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, Old (allPairs (Fin n)) N B (s+h) (P (s+h))

/-- The coefficient, search transcript and optimality play no role in
this estimate for the twelve explicit coordinate lists. -/
theorem root_row_order {k : RootKind} {x : ℝ → ℝ} {Y : ℝ × ℝ → Fin n → Plane}
    (H : Charts k x s Y) :
    TwoSided (motion s (lifted (radicand k x) Y)) (exponent 1) := by
  obtain ⟨hz,c,hc,hd⟩ := simple (chart_start H)
  obtain ⟨hy,D,hr,he⟩ := chart_readout H
  exact root_motion hz hc hd hy hr he

/-- The other five lists, including two right limits after a jump. -/
theorem linear_row_order (H : LinearCharts s P) :
    TwoSided (motion s P) (exponent 0) :=
  regular_motion (linear_differentiable H)

/-- The manuscript uses one distance per unordered pair. The right trace
and the value computed using all ordered pairs are both divided by two. -/
def PositiveLoss (n : ℕ) (s : ℝ) (k : ℕ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ Tendsto
    (fun h => (maximumScore (allPairs (Fin n)) (Trace N B (s^2)) / 2 - value n (s+h)) /
      h ^ exponent k) (𝓝[>] 0) (𝓝 a)

private lemma normalized_loss {k : ℕ}
    (h : ∃ a : ℝ, 0 < a ∧ Tendsto
      (fun u => rightLoss (allPairs (Fin n)) N B s u / u ^ exponent k)
        (𝓝[>] 0) (𝓝 a)) : PositiveLoss n s k := by
  obtain ⟨a,ha,hl⟩ := h
  refine ⟨a/2,by positivity,(hl.div_const 2).congr' ?_⟩
  filter_upwards with u
  rw [← right_identity, jump, value]
  ring

/-- All twelve singular onsets have a strictly positive square-root
coefficient when the listed row wins immediately on the right. -/
theorem root_loss {k : RootKind} {x : ℝ → ℝ} {Y : ℝ × ℝ → Fin n → Plane}
    (hn : 2 ≤ n) (hs : 0 < s) (H : Charts k x s Y)
    (ho : RightOptimal s (lifted (radicand k x) Y)) : PositiveLoss n s 1 := by
  obtain ⟨_,_,_,alt⟩ := branch_analysis (zero_eligible _ (by simpa using hn))
    hs ho (root_row_order H)
  exact normalized_loss (alt.resolve_left fun h => Nat.one_ne_zero h.1)

/-- The five smooth onsets exclude a constant right-hand optimum. -/
private lemma linear_moves (H : LinearCharts s P) {u : ℝ} (hu : 0 < u) :
    P (s+u) ≠ P s := by
  intro he
  cases H with
  | sixIII _ =>
    have h : s+u = s := congrArg (fun y : Fin 6 → Plane => y 1 0) he
    linarith
  | sixV _ =>
    have h : s+u = s := congrArg (fun y : Fin 6 → Plane => y 1 0) he
    linarith
  | sixVIII ht =>
    have h : 1-2*Real.sqrt ((s+u)^2-1/4) = 1-2*Real.sqrt (s^2-1/4) :=
      congrArg (fun y : Fin 6 → Plane => y 2 0) he
    have eq : Real.sqrt ((s+u)^2-1/4) = Real.sqrt (s^2-1/4) := by linarith
    have h1 : 1/2 < s := by linarith [ht.1]
    have h2 : 1/2 < s+u := by linarith
    have ht' := Real.sq_sqrt (show 0 ≤ (s+u)^2-1/4 by nlinarith)
    rw [eq,Real.sq_sqrt (by nlinarith : 0 ≤ s^2-1/4)] at ht'
    nlinarith
  | sevenIII _ =>
    have h : 1-(s+u) = 1-s := congrArg (fun y : Fin 7 → Plane => y 4 1) he
    linarith
  | sevenV _ =>
    have h : 1-(s+u) = 1-s := congrArg (fun y : Fin 7 → Plane => y 4 1) he
    linarith

theorem linear_loss (hn : 2 ≤ n) (hs : 0 < s) (H : LinearCharts s P)
    (ho : RightOptimal s P) : PositiveLoss n s 0 := by
  obtain ⟨_,_,_,alt⟩ := branch_analysis (zero_eligible _ (by simpa using hn))
    hs ho (linear_row_order H)
  apply normalized_loss
  refine alt.resolve_left fun h => ?_
  obtain ⟨u,he,hp⟩ := (h.2.and self_mem_nhdsWithin).exists
  exact linear_moves H (show 0 < u from hp) he

/-- Endpoint data from the coordinate tables, indexed by the incoming
right branch. The smooth case is for open intervals and constant rows. -/
inductive AtlasRow {n : ℕ} (s : ℝ) : (ℝ → Fin n → Plane) → ℕ → Prop
  | interior {P} : DifferentiableAt ℝ P s → AtlasRow s P 0
  | regular {P} : LinearCharts s P → AtlasRow s P 0
  | root {k x Y} : Charts (n := n) k x s Y →
      AtlasRow s (lifted (radicand k x) Y) 1

/-- The index of a chart is checked against both the actual deletion
iterator on its limiting tuple and the minimum over the entire trace. -/
theorem atlas_depth (hn : 2 ≤ n) (hs : 0 < s) (ho : RightOptimal s P)
    {j : ℕ} (h : AtlasRow s P j) :
    P s ∈ Winners (allPairs (Fin n)) N B (s^2) ∧
    rounds N B (s^2) (P s) = j ∧ bestDepth (allPairs (Fin n)) N B (s^2) = j := by
  apply branch_depth (zero_eligible _ (by simpa using hn)) hs ho
  cases h with
  | interior hd => exact regular_motion hd
  | regular h => exact linear_row_order h
  | root h => exact root_row_order h

/-- Precisely the outside input used here: one right-hand winner from
the tables at the base spacing. In particular no membership at the
unperturbed level and no choice among left-hand optimizers is required. -/
def AtlasAt (n : ℕ) (s : ℝ) : Prop :=
  ∃ (P : ℝ → Fin n → Plane) (j : ℕ), RightOptimal s P ∧ AtlasRow s P j

/-- Transfer of the Paper I classification to all positive interior levels.
The global search establishing the atlas is a separate computer-assisted
argument with explicit inputs to this development. -/
theorem depth_le_one
    (atlas : ∀ m : ℕ, 2 ≤ m → m ≤ 9 → ∀ r : ℝ, 0 < r →
      (∃ u : ℝ, r < u ∧ (levelAt (V := Fin m) N B u).Nonempty) → AtlasAt m r)
    (hn : 2 ≤ n) (hu : n ≤ 9) (hs : 0 < s)
    (room : ∃ u : ℝ, s < u ∧ (levelAt (V := Fin n) N B u).Nonempty) :
    bestDepth (allPairs (Fin n)) N B (s^2) ≤ 1 := by
  obtain ⟨P,j,ho,h⟩ := atlas n hn hu s hs room
  rw [(atlas_depth hn hs ho h).2.2]
  cases h <;> decide

end Separation.Square
