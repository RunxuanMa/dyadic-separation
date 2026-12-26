import Separation.JumpTriangular
import Separation.JumpWindow

/-! # Surplus packing capacity and the rigid core at a jump -/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance
open scoped Classical

/-- Below triangular saturation, a largest strict packing has enough
surplus sites to absorb a proportion `r²` of the original population. -/
theorem triangle_capacity {t r : ℝ} {n : ℕ} (hn : 1 ≤ n) (ht : 0 < t)
    (hr : 0 < r) (hr' : r ≤ 1/10) (hs : t ≤ r^4/10^100)
    (ha : 4*r^2 ≤ 1-alpha*n*t^2) :
    ∀ P : Finset Plane, Pack t P → (∀ Q, Pack t Q → Q.card ≤ P.card) →
      (1+r^2)*(n:ℝ) ≤ P.card := by
  intro P _ hm
  by_contra! h
  have hα := alpha_pos
  have hα' : alpha ≤ 1 := by nlinarith [alpha_sq]
  have hr2 : r^2 ≤ 1 := by nlinarith
  have ht2 : t ≤ r^2 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hr2 (sq_nonneg r),sq_nonneg r]
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hsmall : t < 1 := by
    linarith only [ha,ht2,mul_pos (mul_pos hα hn') (sq_pos_of_pos ht)]
  let k := P.card + 1
  have hk : alpha*k*t^2 < (1-t)^2 := by
    have h1 := mul_lt_mul_of_pos_left h (mul_pos hα (sq_pos_of_pos ht))
    have h2 := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+r^2)
    have h3 := mul_le_mul_of_nonneg_right hα' (sq_nonneg t)
    unfold k
    push_cast
    linarith only [h1,h2,h3,ht2,sq_nonneg r,sq_nonneg (r^2)]
  have hs' : Real.sqrt (alpha*k)*t < 1-t := by
    have hsq : (Real.sqrt (alpha*k)*t)^2 < (1-t)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      exact hk
    nlinarith only [hsq,hsmall]
  have hs'' : t < (Real.sqrt (alpha*k)+1)⁻¹ := by
    rw [← one_div,lt_div_iff₀ (by positivity)]
    linarith
  obtain ⟨x,hx⟩ := triangle_feasible k
  have hc := fits ht hm x (fun i => inside_iff.mpr (hx.2 i)) (by
    intro i j hne
    nlinarith [hx.1 i j hne,norm_nonneg (x i-x j)])
  rw [Fintype.card_fin] at hc
  exact (Nat.not_succ_le_self P.card) hc

/-- At a jump every globally maximizing tuple has a nonempty blocked
core. Otherwise the tuple would belong to the right trace. -/
theorem event_blocked {n : ℕ} {t : ℝ} {x : Fin n → Plane}
    (hn : 2 ≤ n) (he : Event n t) (hx : Old (allPairs (Fin n)) N B t x) :
    ∃ I : Finset (Fin n), I.Nonempty ∧ Cube.Blocked x (t^2) I := by
  refine ⟨(fixedSet N B (t^2) x).toFinset,Set.toFinset_nonempty.mpr
    (Set.nonempty_iff_ne_empty.mpr ?_),Cube.blocked_core _ _⟩
  intro hempty
  have htr : x ∈ Trace N B (t^2) := (mem_trace_iff ..).mpr ⟨hx.1,hempty⟩
  have hc := (zero_eligible (Fin n) (by simpa using hn)).compact.of_isClosed_subset
    (isClosed_level N B (t^2) 0) (level_subset_zero t)
  have hmax := (attained (allPairs (Fin n)) (isCompact_trace N B _ hc) ⟨x,htr⟩).2 x htr
  rw [hx.2] at hmax
  exact he.2.2.not_ge (sub_nonpos.mpr (div_le_div_of_nonneg_right hmax (by norm_num)))

end Separation.Square.Jump
