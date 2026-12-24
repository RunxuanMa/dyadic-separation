import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Constructing the lower opening bound

For an active pair use `A` equal to the derivative of the squared distance and
`D` equal to the relative displacement. Thus `gain` is the exact increase of
the squared distance. The construction works in real normed spaces.
-/
namespace Separation.Arc

variable {E F I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (A : I → E →L[ℝ] ℝ) (D : I → E →L[ℝ] F) (B : J → E →L[ℝ] ℝ)

def gain (i : I) (z : E) : ℝ := A i z + ‖D i z‖ ^ 2

def Opens (S : Finset I) (W : Finset J) (k : ℕ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    ∃ z : E, ‖z‖ ≤ r ∧ (∀ i ∈ S, c * r ^ (2 ^ k : ℕ) ≤ gain A D i z) ∧
      ∀ j ∈ W, 0 ≤ B j z

/-- A finite chain of simultaneous release directions. Pair and wall rows
    retained in the next system are silent at the current scale. -/
inductive Witness : Finset I → Finset J → ℕ → Prop
  | stop {S W} (v : E)
      (pairs : ∀ i ∈ S, 0 < A i v)
      (walls : ∀ j ∈ W, 0 ≤ B j v) : Witness S W 0
  | step {S W S' W' k} (v : E)
      (pairs : ∀ i ∈ S, (i ∈ S' ∧ A i v = 0 ∧ D i v = 0) ∨
        (0 ≤ A i v ∧ (0 < A i v ∨ D i v ≠ 0)))
      (walls : ∀ j ∈ W, (j ∈ W' ∧ B j v = 0) ∨ 0 < B j v)
      (tail : Witness S' W' k) : Witness S W (k+1)

variable {A D B} {S : Finset I} {W : Finset J} {k : ℕ}

/-- A common positive constant for a finite family of downward-stable statements. -/
private lemma common {T : Finset I} {P : I → ℝ → Prop}
    (h : ∀ i ∈ T, ∃ a : ℝ, 0 < a ∧ ∀ b ≤ a, P i b) :
    ∃ a : ℝ, 0 < a ∧ ∀ b ≤ a, ∀ i ∈ T, P i b := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert i T _ ih =>
      obtain ⟨a, ha, ha'⟩ := h i (Finset.mem_insert_self _ _)
      obtain ⟨b, hb, hb'⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
      refine ⟨min a b, lt_min ha hb, ?_⟩
      intro e he j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact ha' e (he.trans (min_le_left _ _))
      · exact hb' e (he.trans (min_le_right _ _)) j hj'

/-- A moving row tolerates an arbitrary sufficiently small quadratic remainder.
    The case of pure transverse motion is included. -/
lemma released (f : E →L[ℝ] ℝ) (g : E →L[ℝ] F) (v : E)
    (hf : 0 ≤ f v) (hm : 0 < f v ∨ g v ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ b ≤ a, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ w : E, ‖w‖ ≤ b * r^2 →
        b * r^2 ≤ f (r • v + w) + ‖g (r • v + w)‖ ^ 2 := by
  have hu : 0 < f v + ‖g v‖ ^ 2 / 2 := by
    rcases hm with hp | hp
    · positivity
    · have : 0 < ‖g v‖ := norm_pos_iff.mpr hp
      positivity
  have hl : 0 < 1 + ‖f‖ + ‖g‖ ^ 2 := by positivity
  refine ⟨min 1 ((f v + ‖g v‖ ^ 2 / 2) / (1 + ‖f‖ + ‖g‖ ^ 2)),
    lt_min one_pos (div_pos hu hl), ?_⟩
  intro b hb r hr hr1 w hw
  have hscale := mul_le_mul_of_nonneg_right
    ((le_div_iff₀ hl).mp (hb.trans (min_le_right _ _))) (sq_nonneg r)
  have hw1 : ‖w‖ ≤ 1 :=
    calc
      ‖w‖ ≤ b * r^2 := hw
      _ ≤ 1 * r^2 := mul_le_mul_of_nonneg_right (hb.trans (min_le_left _ _)) (sq_nonneg _)
      _ ≤ 1 := by simpa using pow_le_one₀ (n := 2) hr.le hr1
  have hfw : -(f w) ≤ ‖f‖ * (b * r^2) := by
    have h := f.le_opNorm w
    rw [Real.norm_eq_abs] at h
    exact (neg_le_abs _).trans (h.trans (mul_le_mul_of_nonneg_left hw (norm_nonneg f)))
  have hgw : ‖g w‖ ^ 2 ≤ ‖g‖ ^ 2 * (b * r^2) := by
    calc
      _ ≤ (‖g‖ * ‖w‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (g.le_opNorm w) _
      _ = ‖g‖^2 * ‖w‖^2 := mul_pow _ _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact (show ‖w‖^2 ≤ ‖w‖ by nlinarith [norm_nonneg w]).trans hw
  have htri : r * ‖g v‖ ≤ ‖g (r • v + w)‖ + ‖g w‖ := by
    have h := norm_sub_le (g (r • v + w)) (g w)
    rw [← map_sub, add_sub_cancel_right, map_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos hr] at h
    exact h
  have hg2 := pow_le_pow_left₀ (by positivity) htri 2
  have hr2 := mul_le_mul_of_nonneg_right (show r ^ 2 ≤ r by nlinarith) hf
  rw [map_add f, map_smul f, smul_eq_mul]
  nlinarith only [hscale, hfw, hgw, hg2, hr2, sq_nonneg (‖g (r • v + w)‖ - ‖g w‖)]


/-- Nested dyadic polynomial arcs. Each recursive argument is a positive
    constant times the square of the preceding argument. -/
inductive Dyadic : ℕ → (ℝ → E) → Prop
  | first (v : E) : Dyadic 0 (fun r => r • v)
  | prepend {k : ℕ} {q : ℝ → E} (v : E) {a : ℝ} (ha : 0 < a)
      (h : Dyadic k q) : Dyadic (k+1) (fun r => r • v + q (a * r^2))

lemma Dyadic.rescale {q : ℝ → E} (hq : Dyadic k q) {a : ℝ} (ha : 0 < a) :
    Dyadic k (fun r => q (a * r)) := by
  cases hq with
  | first v =>
      simpa only [smul_smul, mul_comm] using Dyadic.first (a • v)
  | @prepend k q v b hb h =>
      have heq : (fun r : ℝ => (a*r) • v + q (b * (a*r)^2)) =
          (fun r : ℝ => r • (a • v) + q ((b * a^2) * r^2)) := by
        funext r
        rw [smul_smul, mul_comm r a, mul_pow, mul_assoc b]
      rw [heq]
      exact Dyadic.prepend (a • v) (by positivity) h

/-- The same polynomial arc works simultaneously at every small radius. -/
def HasArc (A : I → E →L[ℝ] ℝ) (D : I → E →L[ℝ] F) (B : J → E →L[ℝ] ℝ)
    (S : Finset I) (W : Finset J) (k : ℕ) : Prop :=
  ∃ q : ℝ → E, Dyadic k q ∧ ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r < δ →
      ‖q r‖ ≤ r ∧ (∀ i ∈ S, c * r ^ (2 ^ k : ℕ) ≤ gain A D i (q r)) ∧
      ∀ j ∈ W, 0 ≤ B j (q r)

private lemma normalize {q : ℝ → E} (hq : Dyadic k q)
    {M c δ : ℝ} (hM : 0 < M) (hc : 0 < c) (hδ : 0 < δ)
    (h : ∀ r : ℝ, 0 < r → r < δ →
      ‖q r‖ ≤ M * r ∧ (∀ i ∈ S, c * r ^ (2 ^ k : ℕ) ≤ gain A D i (q r)) ∧
      ∀ j ∈ W, 0 ≤ B j (q r)) :
    HasArc A D B S W k := by
  have hm := inv_pos.mpr hM
  refine ⟨_, hq.rescale hm, c * M⁻¹ ^ (2^k : ℕ), by positivity, M * δ,
    mul_pos hM hδ, ?_⟩
  intro r hr hr'
  obtain ⟨hrn, hp, hw⟩ := h (M⁻¹ * r) (mul_pos hm hr) ((inv_mul_lt_iff₀ hM).mpr hr')
  refine ⟨?_, ?_, hw⟩
  · simpa only [mul_inv_cancel_left₀ hM.ne'] using hrn
  · intro i hi
    simpa only [mul_pow, mul_assoc] using hp i hi

private lemma straight (v : E)
    (hp : ∀ i ∈ S, 0 < A i v) (hw : ∀ j ∈ W, 0 ≤ B j v) :
    HasArc A D B S W 0 := by
  have he : ∀ i ∈ S, ∃ a : ℝ, 0 < a ∧ ∀ b ≤ a, b ≤ A i v :=
    fun i hi => ⟨A i v, hp i hi, fun _ h => h⟩
  obtain ⟨c, hc, hc'⟩ := common (P := fun i b => b ≤ A i v) he
  refine normalize (Dyadic.first v) (show 0 < ‖v‖ + 1 by positivity) hc one_pos ?_
  intro r hr _
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    linarith
  · intro i hi
    simp only [gain, pow_zero, pow_one, map_smul, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hc' c le_rfl i hi) hr.le, sq_nonneg ‖r • D i v‖]
  · intro j hj
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg hr.le (hw j hj)


private lemma extend_pairs {T : Finset I} (v : E)
    (pairs : ∀ i ∈ S, (i ∈ T ∧ A i v = 0 ∧ D i v = 0) ∨
      (0 ≤ A i v ∧ (0 < A i v ∨ D i v ≠ 0))) :
    ∃ a : ℝ, 0 < a ∧ ∀ b ≤ a, ∀ i ∈ S, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ w : E, ‖w‖ ≤ b * r^2 → ∀ h : ℝ, h ≤ b * r^2 →
      (∀ j ∈ T, h ≤ gain A D j w) → h ≤ gain A D i (r • v + w) := by
  apply common
  intro i hi
  rcases pairs i hi with ⟨hit, hf, hg⟩ | ⟨hf, hm⟩
  · refine ⟨1, one_pos, ?_⟩
    intro b _ r _ _ w _ h _ hT
    simpa [gain, map_add, map_smul, hf, hg] using hT i hit
  · obtain ⟨a, ha, ha'⟩ := released (A i) (D i) v hf hm
    refine ⟨a, ha, ?_⟩
    intro b hb r hr hr1 w hw h hh _
    exact hh.trans (ha' b hb r hr hr1 w hw)

private lemma extend_walls {U : Finset J} (v : E)
    (walls : ∀ j ∈ W, (j ∈ U ∧ B j v = 0) ∨ 0 < B j v) :
    ∃ a : ℝ, 0 < a ∧ ∀ b ≤ a, ∀ j ∈ W, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∀ w : E, ‖w‖ ≤ b * r^2 →
      (∀ l ∈ U, 0 ≤ B l w) → 0 ≤ B j (r • v + w) := by
  apply common
  intro j hj
  rcases walls j hj with ⟨hju, hf⟩ | hf
  · refine ⟨1, one_pos, ?_⟩
    intro b _ r _ _ w _ hU
    simpa [map_add, map_smul, hf] using hU j hju
  · obtain ⟨a, ha, ha'⟩ := released (B j) (0 : E →L[ℝ] ℝ) v hf.le (Or.inl hf)
    refine ⟨a, ha, ?_⟩
    intro b hb r hr hr1 w hw _
    simpa using (norm_nonneg w).trans (hw.trans (ha' b hb r hr hr1 w hw))

/-- Prepend the current velocity at scale r and evaluate the residual
    polynomial at b r². A single b works for every active constraint. -/
private lemma prepend {T : Finset I} {U : Finset J} (v : E)
    (pairs : ∀ i ∈ S, (i ∈ T ∧ A i v = 0 ∧ D i v = 0) ∨
      (0 ≤ A i v ∧ (0 < A i v ∨ D i v ≠ 0)))
    (walls : ∀ j ∈ W, (j ∈ U ∧ B j v = 0) ∨ 0 < B j v)
    (tail : HasArc A D B T U k) :
    HasArc A D B S W (k+1) := by
  obtain ⟨q, hq, c, hc, δ, hδ, h⟩ := tail
  obtain ⟨p, hp, hp'⟩ := extend_pairs v pairs
  obtain ⟨u, hu, hu'⟩ := extend_walls v walls
  let b := min 1 (min p u)
  have hb : 0 < b := lt_min one_pos (lt_min hp hu)
  have hbp : b ≤ p := (min_le_right _ _).trans (min_le_left _ _)
  have hbu : b ≤ u := (min_le_right _ _).trans (min_le_right _ _)
  have hc' : 0 < min b (c * b^(2^k : ℕ)) := lt_min hb (by positivity)
  refine normalize (Dyadic.prepend v hb hq) (show 0 < ‖v‖ + 1 by positivity)
    hc' (lt_min one_pos hδ) ?_
  intro r hr hr'
  have hr1 := (lt_min_iff.mp hr').1.le
  have hbr : b * r^2 ≤ r := calc
    _ ≤ 1 * r^2 := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    _ ≤ r := by nlinarith
  obtain ⟨hn, hT, hU⟩ := h (b * r^2) (by positivity) (hbr.trans_lt (lt_min_iff.mp hr').2)
  have hexp : 2 ≤ (2^(k+1) : ℕ) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left 1 k)
  have hsmall : min b (c * b^(2^k : ℕ)) * r^(2^(k+1) : ℕ) ≤ b * r^2 :=
    mul_le_mul (min_le_left _ _) (pow_le_pow_of_le_one hr.le hr1 hexp) (by positivity) hb.le
  have htail : min b (c * b^(2^k : ℕ)) * r^(2^(k+1) : ℕ) ≤ c * (b * r^2)^(2^k : ℕ) := by
    rw [mul_pow, ← pow_mul, pow_succ' 2 k, ← mul_assoc c]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    linarith [hn.trans hbr]
  · intro i hi
    apply hp' b hbp i hi r hr hr1 _ hn _ hsmall
    exact fun i hi => htail.trans (hT i hi)
  · intro j hj
    exact hu' b hbu j hj r hr hr1 _ hn hU

/-- A finite release witness constructs a dyadic polynomial opening arc. -/
theorem Witness.hasArc (h : Witness A D B S W k) : HasArc A D B S W k := by
  induction h with
  | stop v p w => exact straight v p w
  | step v p w _ ih => exact prepend v p w ih

/-- Every sufficiently small radius admits a displacement in that ball
    with a simultaneous squared-gap increase of at least c r^(2^k). -/
theorem Witness.opens (h : Witness A D B S W k) : Opens A D B S W k := by
  obtain ⟨q, _, c, hc, δ, hδ, hq⟩ := h.hasArc
  exact ⟨c, hc, δ, hδ, fun r hr hr' => ⟨q r, hq r hr hr'⟩⟩

end Separation.Arc

