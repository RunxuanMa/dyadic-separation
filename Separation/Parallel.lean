import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Abel

/-!
# Rigidity of pairwise parallel motions

A configuration containing one noncollinear triangle admits only a common
scaling and a translation if each relative velocity is parallel to its edge.
The proof also handles coincident labels and arbitrary index types.
-/

namespace Separation.Parallel

variable {V E : Type*} [AddCommGroup E] [Module ℝ E]
variable {x v : V → E}

/-- A triangle with two independent sides at its first vertex. -/
def Noncollinear (x : V → E) : Prop :=
  ∃ a b c, LinearIndependent ℝ ![x b - x a, x c - x a]

private theorem pair_iff {u w : E} :
    LinearIndependent ℝ ![u, w] ↔ w ≠ 0 ∧ ∀ r : ℝ, r • w ≠ u :=
  linearIndependent_fin2

private theorem common_multiple {u w : E} (h : LinearIndependent ℝ ![u, w])
    {r s : ℝ} (eq : r • u = s • w) : r = 0 ∧ s = 0 := by
  obtain ⟨hw, independent⟩ := pair_iff.mp h
  have hr : r = 0 := by
    by_contra hn
    apply independent (r⁻¹ * s)
    rw [mul_smul, ← eq, inv_smul_smul₀ hn]
  rw [hr, zero_smul] at eq
  exact ⟨hr, (smul_eq_zero.mp eq.symm).resolve_right hw⟩

/-- Two scalings from a common anchor agree on a noncollinear triangle. -/
private theorem triangle {a b c : V} {r s : ℝ}
    (ind : LinearIndependent ℝ ![x b - x a, x c - x a])
    (ab : v b - v a = r • (x b - x a))
    (ac : v c - v a = s • (x c - x a))
    (bc : ∃ t : ℝ, v b - v c = t • (x b - x c)) : r = s := by
  obtain ⟨t, ht⟩ := bc
  have eq : (r - t) • (x b - x a) = (s - t) • (x c - x a) := by
    rw [sub_smul, sub_smul, ← ab, ← ac, sub_eq_sub_iff_sub_eq_sub,
      ← smul_sub, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ht]
  obtain ⟨h₁, h₂⟩ := common_multiple ind eq
  exact (sub_eq_zero.mp h₁).trans (sub_eq_zero.mp h₂).symm

private theorem first_ne_zero {u w : E} (ind : LinearIndependent ℝ ![u, w]) :
    u ≠ 0 := by
  intro hu
  apply (pair_iff.mp ind).2 0
  rw [zero_smul, hu]

/-- Every nonzero side extends one edge of the anchor triangle to
another noncollinear triangle. -/
private theorem extend_triangle {u w z : E} (ind : LinearIndependent ℝ ![u, w])
    (hz : z ≠ 0) :
    LinearIndependent ℝ ![z, u] ∨ LinearIndependent ℝ ![z, w] := by
  rw [pair_iff, pair_iff]
  by_cases h : ∀ r : ℝ, r • u ≠ z
  · exact Or.inl ⟨first_ne_zero ind, h⟩
  · obtain ⟨r, hr⟩ := not_forall.mp h
    have eq := not_not.mp hr
    refine Or.inr ⟨(pair_iff.mp ind).1, ?_⟩
    intro s hs
    obtain ⟨h₁, _⟩ := common_multiple ind (eq.trans hs.symm)
    exact hz (eq.symm.trans (by rw [h₁, zero_smul]))

/-- Pairwise parallelism reduces to a single scalar on every edge. -/
theorem homothety (hn : Noncollinear x)
    (hp : ∀ i j, ∃ r : ℝ, v i - v j = r • (x i - x j)) :
    ∃ r : ℝ, ∀ i j, v i - v j = r • (x i - x j) := by
  obtain ⟨a, b, c, habc⟩ := hn
  obtain ⟨r, hr⟩ := hp b a
  obtain ⟨s, hs⟩ := hp c a
  have eq := triangle habc hr hs (hp b c)
  subst s
  have anchor (i : V) : v i - v a = r • (x i - x a) := by
    obtain ⟨t, ht⟩ := hp i a
    by_cases h : x i - x a = 0
    · rw [ht, h, smul_zero, smul_zero]
    rcases extend_triangle habc h with hi | hi
    · rw [ht, triangle hi ht hr (hp i b)]
    · rw [ht, triangle hi ht hs (hp i c)]
  refine ⟨r, fun i j => ?_⟩
  rw [← sub_sub_sub_cancel_right (v i) (v j) (v a), anchor i, anchor j,
    ← smul_sub, sub_sub_sub_cancel_right]

/-- The equivalent affine form exhibits the common translation. -/
theorem affine_form (hn : Noncollinear x)
    (hp : ∀ i j, ∃ r : ℝ, v i - v j = r • (x i - x j)) :
    ∃ (r : ℝ) (u : E), ∀ i, v i = r • x i + u := by
  obtain ⟨r, hr⟩ := homothety hn hp
  obtain ⟨a, _, _, _⟩ := hn
  refine ⟨r, v a - r • x a, fun i => ?_⟩
  have h := hr i a
  rw [smul_sub] at h
  rw [sub_eq_iff_eq_add.mp h]
  abel

/-- With two labels a single relative displacement suffices. -/
theorem two_labels {a b : V} (cover : ∀ i, i = a ∨ i = b)
    (hp : ∀ i j, ∃ r : ℝ, v i - v j = r • (x i - x j)) :
    ∃ r : ℝ, ∀ i j, v i - v j = r • (x i - x j) := by
  obtain ⟨r, hr⟩ := hp a b
  refine ⟨r, fun i j => ?_⟩
  rcases cover i with rfl | rfl <;> rcases cover j with rfl | rfl
  · simp
  · exact hr
  · simpa only [neg_sub, ← smul_neg] using congrArg Neg.neg hr
  · simp

/-- When no triangle is independent, differences from any nonconstant
anchor pair give a parametrization of the entire configuration. -/
theorem collinear_from_pair (hn : ¬ Noncollinear x) {a b : V} (hab : x b ≠ x a) :
    ∀ i, ∃ r : ℝ, x i - x a = r • (x b - x a) := by
  intro i
  by_contra miss
  apply hn
  refine ⟨a, i, b, pair_iff.mpr ⟨sub_ne_zero.mpr hab, ?_⟩⟩
  intro t ht
  exact miss ⟨t, ht.symm⟩

/-- Includes the degenerate case in which all sites coincide. -/
theorem collinear (hn : ¬ Noncollinear x) :
    ∃ e : E, ∀ i j, ∃ r : ℝ, x i - x j = r • e := by
  by_cases h : ∃ a b, x b ≠ x a
  · obtain ⟨a, b, hab⟩ := h
    refine ⟨x b - x a, fun i j => ?_⟩
    obtain ⟨r, hr⟩ := collinear_from_pair hn hab i
    obtain ⟨s, hs⟩ := collinear_from_pair hn hab j
    exact ⟨r - s, by rw [sub_smul, ← hr, ← hs, sub_sub_sub_cancel_right]⟩
  · have same (i j : V) : x i = x j := not_not.mp (fun e => h ⟨j, i, e⟩)
    exact ⟨0, fun i j => ⟨0, by rw [same i j, sub_self, zero_smul]⟩⟩

/-- It suffices to know parallelism on one orientation of each distinct pair. -/
theorem of_orientations {T : Finset (V × V)}
    (cover : ∀ i j, i ≠ j → (i, j) ∈ T ∨ (j, i) ∈ T)
    (hp : ∀ e ∈ T, ∃ r : ℝ, v e.1 - v e.2 = r • (x e.1 - x e.2)) :
    ∀ i j, ∃ r : ℝ, v i - v j = r • (x i - x j) := by
  intro i j
  by_cases eq : i = j
  · exact ⟨0, by simp [eq]⟩
  rcases cover i j eq with h | h
  · exact hp _ h
  · obtain ⟨r, hr⟩ := hp _ h
    change v j - v i = r • (x j - x i) at hr
    exact ⟨r, by rw [← neg_sub (v j), hr, ← smul_neg, neg_sub]⟩

end Separation.Parallel
