import Separation.Geometry

/-!
# First-order obstruction and finitely many exceptional thresholds

Reverse the active wall inequalities and minimize the largest squared
distance along the active pair list. The realized level is optimal for
this convex minimax problem exactly when first-order opening fails.
Consequently each pattern of active pairs and walls realizes at most
one obstructed level. No compactness or definability argument is used.
-/

noncomputable section
namespace Separation.Geometry
open Deletion Filter Topology Set
open scoped RealInnerProductSpace

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : V → E) (n : F → E) (b : F → ℝ) (s : ℝ)

/-- Reverse only the walls of the pattern. Every such competitor Q has
at least one listed pair of squared distance at least s. -/
def ReverseBound (S : State V F) : Prop :=
  ∀ Q : V → E, (∀ i f, S.walls i f → ⟪n f, Q i⟫ ≤ b f) →
    ∃ i j, S.graph.Adj i j ∧ s ≤ ‖Q i - Q j‖^2

/-- A competitor beating the minimax level gives a strict opening chord. -/
theorem reverseBound_of_obstructed
    (h : ¬OpenStop (model P n) (active P n b s)) :
    ReverseBound n b s (active P n b s) := by
  intro Q hw
  by_contra hnone
  have hp (i j : V) (he : (active P n b s).graph.Adj i j) :
      0 < row (model P n) (P-Q) i j := by
    have hlt : ‖Q i - Q j‖^2 < s := lt_of_not_ge fun hl => hnone ⟨i,j,he,hl⟩
    have hg := pair_gain P (i,j) (Q-P)
    change ‖(P i + (Q i - P i)) - (P j + (Q j - P j))‖ ^ 2 =
      ‖P i - P j‖ ^ 2 + (A P (i,j) (Q-P) + ‖D (i,j) (Q-P)‖ ^ 2) at hg
    rw [add_sub_cancel,add_sub_cancel,he.2,← neg_sub P Q,map_neg,row_eq P n] at hg
    change ‖Q i - Q j‖^2 = s + (-(2 * row (model P n) (P-Q) i j) +
      ‖D (i,j) (-(P-Q))‖ ^ 2) at hg
    linarith [sq_nonneg ‖D (i,j) (-(P-Q))‖]
  have hv : Admissible (model P n) (active P n b s) (P-Q) := by
    refine ⟨fun i j he => (hp i j he).le,?_⟩
    intro i f he
    change 0 ≤ ⟪n f, P i - Q i⟫
    have heq : ⟪n f, P i⟫ = b f := he
    rw [inner_sub_right,heq]
    exact sub_nonneg.mpr (hw i f he)
  exact h (fun i j he hf => (hp i j he).ne' (hf (P-Q) hv))

variable [Fintype V] [Fintype F]

/-- A strict first-order opening produces a minimax improvement by
taking a sufficiently short step in the opposite direction. -/
theorem obstructed_iff_reverseBound :
    ¬OpenStop (model P n) (active P n b s) ↔ ReverseBound n b s (active P n b s) := by
  refine ⟨reverseBound_of_obstructed P n b s,?_⟩
  intro h hop
  let S := active P n b s
  obtain ⟨v,hv,hgen⟩ := Contact.simultaneous (A P) (B n) (pairs S) (walls S) (pairs S) (A P)
  have hstrict (e : V × V) (he : e ∈ pairs S) : 0 < A P e v := by
    exact lt_of_le_of_ne (hv.1 e he) fun hz =>
      hop _ _ ((mem_pairs S e).mp he) ((forced_iff P n S e).mp (hgen e he hz.symm))
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ e ∈ pairs S, t * ‖D e v‖^2 < A P e v := by
    apply (eventually_all_finset _).mpr
    intro e he
    have hc : Continuous (fun t : ℝ => t * ‖D e v‖^2) := continuous_id.mul continuous_const
    exact (hc.continuousAt.eventually_lt continuousAt_const
      (by simpa using hstrict e he)).filter_mono nhdsWithin_le_nhds
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hsmall⟩ := (ht.and hs).exists
  have hw : ∀ i f, S.walls i f → ⟪n f, (P + (-t) • v) i⟫ ≤ b f := by
    intro i f he
    have heq : ⟪n f, P i⟫ = b f := he
    have hn : 0 ≤ ⟪n f, v i⟫ := hv.2 (i,f) ((mem_walls S _).mpr he)
    rw [Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right,heq]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) hn)
  obtain ⟨i,j,he,hge⟩ := h (P + (-t) • v) hw
  have hh := hsmall (i,j) ((mem_pairs S _).mpr he)
  have hg := pair_gain P (i,j) ((-t) • v)
  rw [map_smul,smul_eq_mul,map_smul,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht] at hg
  change ‖(P + (-t) • v) i - (P + (-t) • v) j‖^2 =
    ‖P i - P j‖^2 + ((-t)*A P (i,j) v + (t*‖D (i,j) v‖)^2) at hg
  rw [he.2] at hg
  nlinarith [mul_lt_mul_of_pos_left hh ht]


/-- If a blocked pattern is contained in any other realized pattern,
the other level is no smaller. Inclusion also covers equality. -/
theorem level_mono_of_obstruction (h : ¬OpenStop (model P n) (active P n b s))
    {Q : V → E} {t : ℝ}
    (hp : pairs (active P n b s) ⊆ pairs (active Q n b t))
    (hw : walls (active P n b s) ⊆ walls (active Q n b t)) : s ≤ t := by
  have wf : ∀ i f, (active P n b s).walls i f → ⟪n f, Q i⟫ ≤ b f := by
    intro i f he
    have heq : ⟪n f, Q i⟫ = b f :=
      (mem_walls (active Q n b t) (i,f)).mp (hw ((mem_walls _ _).mpr he))
    exact heq.le
  obtain ⟨i,j,he,hle⟩ := reverseBound_of_obstructed P n b s h Q wf
  have heq : ‖Q i - Q j‖ ^ 2 = t :=
    ((mem_pairs (active Q n b t) (i,j)).mp (hp ((mem_pairs _ _).mpr he))).2
  exact hle.trans_eq heq

/-- All squared thresholds with a first-order obstruction. Feasibility
of the remaining constraints is intentionally not required. -/
def ObstructionLevels (V : Type*) (n : F → E) (b : F → ℝ) : Set ℝ :=
  {s | ∃ P : V → E, ¬OpenStop (model P n) (active P n b s)}

private theorem obstruction_embedding :
    Nonempty (↥(ObstructionLevels V n b) ↪ Finset (V × V) × Finset (V × F)) := by
  let X := ↥(ObstructionLevels V n b)
  have hex : ∀ x : X, ∃ P : V → E, ¬OpenStop (model P n) (active P n b x.val) :=
    fun x => x.property
  choose P hP using hex
  let code (x : X) := (pairs (active (P x) n b x.val), walls (active (P x) n b x.val))
  have hm (x y : X) (h : code x = code y) : x.val ≤ y.val :=
    level_mono_of_obstruction (P x) n b x.val (hP x) (Q := P y) (t := y.val)
      (Finset.Subset.refl _ |>.trans (le_of_eq (congrArg Prod.fst h)))
      (Finset.Subset.refl _ |>.trans (le_of_eq (congrArg Prod.snd h)))
  exact ⟨⟨code, fun x y h => Subtype.ext (le_antisymm (hm x y h) (hm y x h.symm))⟩⟩

/-- There are finitely many first-order exceptional squared thresholds,
even for an unbounded container or an infinite-dimensional ambient space. -/
theorem finite_obstruction_levels : (ObstructionLevels V n b).Finite := by
  obtain ⟨e⟩ := obstruction_embedding (V := V) n b
  exact Set.finite_coe_iff.mp (Finite.of_injective e e.injective)

/-- A crude explicit bound counting all ordered pair and wall patterns. -/
theorem card_obstruction_levels :
    Nat.card ↥(ObstructionLevels V n b) ≤
      2 ^ (Fintype.card V * Fintype.card V + Fintype.card V * Fintype.card F) := by
  obtain ⟨e⟩ := obstruction_embedding (V := V) n b
  exact (Nat.card_le_card_of_injective e e.injective).trans_eq (by
    rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_finset,
      Fintype.card_finset,Fintype.card_prod,Fintype.card_prod,pow_add])

variable [FiniteDimensional ℝ E]

/-- In particular all weak local maxima of separation occur at finitely
many levels. Motions at unchanged separation are allowed. -/
theorem finite_no_gain_levels :
    {s : ℝ | ∃ P : V → E, RealFeas n b s P 0 ∧ NoGain P n b s}.Finite := by
  apply (finite_obstruction_levels (V := V) n b).subset
  rintro s ⟨Q,hf,hn⟩
  refine ⟨Q,?_⟩
  intro ho
  have he : depth (model Q n) (active Q n b s) = 0 := by
    by_contra h
    exact before_depth _ _ (Nat.pos_of_ne_zero h) (.inl ho)
  apply (no_gain_iff_core_nonempty Q n b s hf).mp hn
  rw [← openStop_iff_core_empty,he]
  exact ho

end Separation.Geometry
end

