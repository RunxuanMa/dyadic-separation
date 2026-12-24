import Separation.Alternative
import Separation.RightSlope

/-! # Pair multiplier sums and one-sided directional programs -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}



abbrev Incidence (V F : Type*) := (V × V) ⊕ (V × F)
def rows (x : V → E) (n : F → E) : Incidence V F → (V → E) →L[ℝ] ℝ :=
  Sum.elim (A x) (B n)
def sites (S : State V F) : Finset (Incidence V F) := (pairs S).disjSum (walls S)
def demand (s : ℝ) : Incidence V F → ℝ := Sum.elim (fun _ => 2*s) (fun _ => 0)

def tangent (x : V → E) (n : F → E) (b : F → ℝ) (s r : ℝ) (v : V → E) :=
  ∀ i ∈ sites (active x n b (s^2)), r*demand s i ≤ rows x n i v

/-- The pair rows use squared lengths. The factor 2s converts the total
to the unit-normal multipliers of ordinary lengths. -/
def totals (T : Finset (V × V)) (x : V → E) (n : F → E) (b : F → ℝ) (s : ℝ) : Set ℝ :=
  {a | ∃ w : Incidence V F → ℝ, (∀ i, 0 ≤ w i) ∧
    (∀ v, ∑ i ∈ sites (active x n b (s^2)), w i * rows x n i v = -gradient T x v) ∧
    ∑ i ∈ sites (active x n b (s^2)), w i * demand s i = a}

omit [FiniteDimensional ℝ E] in
lemma tangent_iff {v : V → E} {r : ℝ} :
    tangent x n b s r v ↔
      (∀ e ∈ pairs (active x n b (s^2)), r*(2*s) ≤ A x e v) ∧
      ∀ w ∈ walls (active x n b (s^2)), 0 ≤ B n w v := by
  constructor
  · intro h
    exact ⟨fun e he => h (.inl e) (Finset.inl_mem_disjSum.mpr he),
      fun w hw => by
        simpa only [demand,rows,Sum.elim_inr,mul_zero] using h (.inr w) (Finset.inr_mem_disjSum.mpr hw)⟩
  rintro ⟨h1,h2⟩ (e|w) hi
  · exact h1 e (Finset.inl_mem_disjSum.mp hi)
  simpa only [demand,rows,Sum.elim_inr,mul_zero] using h2 w (Finset.inr_mem_disjSum.mp hi)

omit [FiniteDimensional ℝ E] in
lemma backward_iff {v : V → E} : tangent x n b s (-1) v ↔ Motion n b s x v := by
  simp only [tangent_iff,neg_one_mul,Motion]

omit [FiniteDimensional ℝ E] in
lemma forward_iff {v : V → E} : tangent x n b s 1 v ↔ Advance n b s x v := by
  simp only [tangent_iff,one_mul,Advance]

omit [FiniteDimensional ℝ E] in
lemma dual_bound {v : V → E} {r a : ℝ}
    (ha : a ∈ totals T x n b s) (hv : tangent x n b s r v) :
    r*a ≤ -gradient T x v := by
  obtain ⟨w,hw,hg,rfl⟩ := ha
  rw [← hg,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hv i hi) (hw i)

omit [FiniteDimensional ℝ E] in
lemma dual_attained {v : V → E} {r : ℝ} (hv : tangent x n b s r v)
    (hu : ∀ z, tangent x n b s r z → gradient T x z ≤ gradient T x v) :
    ∃ a ∈ totals T x n b s, r*a = -gradient T x v := by
  obtain ⟨w,hw,he,hh⟩ := active_dual (g := -gradient T x) (rows x n)
    (sites (active x n b (s^2))) (fun i => r*demand s i) hv (fun z hz => neg_le_neg (hu z hz))
  refine ⟨_,⟨w,hw,he,rfl⟩,?_⟩
  rw [Finset.mul_sum]
  exact (Finset.sum_congr rfl (fun i _ => mul_left_comm r (w i) _)).trans hh

omit [FiniteDimensional ℝ E] in
theorem totals_nonempty (H : LeftData T n b s) (hx : Old T n b s x) :
    (totals T x n b s).Nonempty := by
  have hv : tangent x n b s 0 0 := fun i _ => by rw [zero_mul,map_zero]
  obtain ⟨a,ha,_⟩ := dual_attained (T := T) hv (by
    intro v hv
    by_cases hn : v = 0
    · rw [hn]
    rw [map_zero]
    have h := tangent_iff.mp hv
    simp only [zero_mul] at h
    exact (H.negative hx v h hn).le)
  exact ⟨a,ha⟩

omit [FiniteDimensional ℝ E] in
theorem least_multiplier {v : V → E} (hv : Motion n b s x v)
    (hu : ∀ z, Motion n b s x z → gradient T x z ≤ gradient T x v) :
    IsLeast (totals T x n b s) (gradient T x v) := by
  have hm := backward_iff.mpr hv
  obtain ⟨a,ha,he⟩ := dual_attained hm (fun z h => hu z (backward_iff.mp h))
  refine ⟨by rwa [show gradient T x v = a by linarith],fun c hc => ?_⟩
  linarith [dual_bound hc hm]

omit [FiniteDimensional ℝ E] in
theorem greatest_multiplier {v : V → E} (hv : Advance n b s x v)
    (hu : ∀ z, Advance n b s x z → gradient T x z ≤ gradient T x v) :
    IsGreatest (totals T x n b s) (-gradient T x v) := by
  have hm := forward_iff.mpr hv
  obtain ⟨a,ha,he⟩ := dual_attained hm (fun z h => hu z (forward_iff.mp h))
  refine ⟨by rwa [← he,one_mul],fun c hc => ?_⟩
  simpa using dual_bound hc hm

end Separation.Geometry
