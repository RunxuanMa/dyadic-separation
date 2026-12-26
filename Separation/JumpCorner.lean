import Separation.JumpCornerGrid
import Separation.Characterizations

/-! # No jump below a constant times the inverse square root of the population

This bound applies to optimizers. It does not require every feasible configuration
at the same spacing to be approachable from larger spacings.
-/
noncomputable section
namespace Separation.Square
open Geometry Distance Cube Filter Topology Finset JumpCorner
open scoped RealInnerProductSpace Classical

variable {n : ℕ} {t : ℝ} {x : Fin n → Plane}

/-- Dilate each quadrant around its own corner. All active contacts
grow strictly to first order, even for a nonunique optimum. -/
theorem jumpCorner_open (hn : 2 ≤ n) (ht : 0 < t) (hs : t * Real.sqrt n ≤ 1/100)
    (hx : Old (allPairs (Fin n)) N B t x) :
    Deletion.OpenStop (model x N) (active x N B (t^2)) := by
  let c (i : Fin n) : Plane := WithLp.toLp 2 (fun a => if x i a < 1/2 then (0:ℝ) else 1)
  have hc (i a) : c i a = if x i a < 1/2 then 0 else 1 := rfl
  have same {i j : Fin n} (hij : Cube.edge x (t^2) i j) : c i = c j := by
    ext a
    have hji : ‖x i-x j‖ = t := (sq_eq_sq₀ (norm_nonneg _) ht.le).mp hij.2
    have hxy := PiLp.norm_apply_le (x i-x j) a
    rw [Real.norm_eq_abs,PiLp.sub_apply,hji,abs_le] at hxy
    have hi := avoid hn ht hs hx i a
    have hj := avoid hn ht hs hx j a
    rw [hc,hc]
    split_ifs with hi' hj' hj'
    · rfl
    · rw [abs_of_neg (sub_neg.mpr hi')] at hi
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hj'))] at hj
      linarith [hxy.1]
    · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hi'))] at hi
      rw [abs_of_neg (sub_neg.mpr hj')] at hj
      linarith [hxy.2]
    rfl
  let v (i : Fin n) := x i - c i
  have hr (i j : Fin n) (hij : Cube.edge x (t^2) i j) :
      0 < Deletion.row (model x N) v i j := by
    have he : v i-v j = x i-x j := by
      unfold v
      rw [same hij]
      abel
    have e := row_eq x N (i,j) v
    change 2 * ⟪x i-x j,v i-v j⟫ = 2 * Deletion.row (model x N) v i j at e
    rw [he,real_inner_self_eq_norm_sq,hij.2] at e
    linarith only [e,sq_pos_of_pos ht]
  have ha : Deletion.Admissible (model x N) (active x N B (t^2)) v := by
    refine ⟨fun i j hij => (hr i j hij).le,?_⟩
    intro i f hf
    change ⟪N f,x i⟫ = B f at hf
    change 0 ≤ ⟪N f,v i⟫
    cases f with
    | inl a =>
      rw [lower] at hf ⊢
      change x i a = 0 at hf
      change 0 ≤ x i a - c i a
      rw [hc,hf]
      norm_num
    | inr a =>
      rw [upper] at hf ⊢
      have hf' : x i a = 1 := neg_injective hf
      change 0 ≤ -(x i a - c i a)
      rw [hc,hf']
      norm_num
  exact fun i j hij h => (hr i j hij).ne (h v ha).symm

theorem jumpCorner_depth (hn : 2 ≤ n) (ht : 0 < t) (hs : t * Real.sqrt n ≤ 1/100)
    (hx : Old (allPairs (Fin n)) N B t x) : rounds N B (t^2) x = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hpos
  exact Deletion.before_depth _ _ hpos (Or.inl (jumpCorner_open hn ht hs hx))

/-- Every maximizing tuple belongs to the right trace. -/
theorem jumpCorner_trace (hn : 2 ≤ n) (ht : 0 < t) (hs : t * Real.sqrt n ≤ 1/100)
    (hx : Old (allPairs (Fin n)) N B t x) : x ∈ Trace N B (t^2) := by
  apply (mem_trace_iff ..).mpr
  refine ⟨hx.1,(Deletion.openStop_iff_core_empty _ _).mp ?_⟩
  have hd := jumpCorner_depth hn ht hs hx
  unfold rounds at hd
  rw [hd,Deletion.iterate_zero]
  exact jumpCorner_open hn ht hs hx

/-- The optimal value with each pair counted once is continuous at every
positive spacing t with t √n ≤ 1/100. Feasibility to the right is automatic. -/
theorem jumpCorner_continuous (hn : 2 ≤ n) (ht : 0 < t) (hs : t * Real.sqrt n ≤ 1/100) :
    ContinuousAt (value n) t := by
  have H := zero_eligible (Fin n) (by simpa using hn)
  have hr := JumpCorner.room ht hs
  have hf := hr.mono (nested ht.le (by linarith : t ≤ 2*t))
  have hc := H.compact.of_isClosed_subset (isClosed_level N B (t^2) 0) (level_subset_zero t)
  obtain ⟨x,hx,he⟩ := (attained (allPairs (Fin n)) hc hf).1
  have hm := jumpCorner_trace hn ht hs (x := x) ⟨hx,he⟩
  obtain ⟨⟨y,hy,he'⟩,hub⟩ := attained (allPairs (Fin n)) (isCompact_trace N B (t^2) hc) ⟨x,hm⟩
  have hEq : maximumScore (allPairs (Fin n)) (Trace N B (t^2)) =
      best (allPairs (Fin n)) N B t :=
    le_antisymm (he'.ge.trans (H.max (trace_subset_level N B (t^2) hy)))
      (he.ge.trans (hub x hm))
  have hright := right_trace_value H ht.le ⟨2*t,by linarith,hr⟩
  rw [hEq] at hright
  have hleft := left_continuous (T := allPairs (Fin n)) (n := N) (b := B) (s := t)
    ⟨H.list,H.wide,ht,H.compact,hf⟩
  refine continuousAt_iff_continuous_left'_right'.mpr ⟨hleft.div_const 2,?_⟩
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun r => r-t) (𝓝[>] t) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.sub_const t,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.mpr (show t < r from hr)
  have h := (hright.comp hg).div_const 2
  simpa only [Function.comp_apply,add_sub_cancel] using h

/-- Include the collision endpoint by the established one-sided result at zero. -/
theorem jumpCorner_continuousOn (hn : 2 ≤ n) :
    ContinuousOn (value n) {t : ℝ | 0 ≤ t ∧ t * Real.sqrt n ≤ 1/100} := by
  intro t ht
  rcases ht.1.eq_or_lt with h|h
  · subst t
    have H := zero_eligible (Fin n) (by simpa using hn)
    exact ((zero_continuous H).div_const 2).mono (fun _ hu => hu.1)
  exact (jumpCorner_continuous hn h ht.2).continuousWithinAt

end Separation.Square
