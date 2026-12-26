import Separation.JumpCrossSize

/-! # The same spacing window excludes both sorts of downward change -/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Cube Filter Topology
variable {n : ℕ} {t : ℝ}

lemma break_optimizer (ht : t ∈ breaks n) :
    ∃ x, Old (allPairs (Fin n)) N B t x := by
  have hr : Room n t := by rcases ht with h|h <;> exact h.2.1
  obtain ⟨s,hs,hf⟩ := hr
  have hc := (square_compact (Fin n)).of_isClosed_subset (isClosed_level N B (t^2) 0)
    (level_subset_zero t)
  exact (attained (allPairs (Fin n)) hc
    (hf.mono (nested (pos_of_break ht).le hs.le))).1

/-- The small-spacing exclusion for jumps also holds for continuous downward
turns, including all continuous square-root losses. -/
theorem break_window (ht : t ∈ breaks n) :
    1/100 < t * Real.sqrt n ∧ t * Real.sqrt n ≤ 2+t := by
  obtain ⟨x,hx⟩ := break_optimizer ht
  have hp := pos_of_break ht
  constructor
  · by_contra! hb
    have hg := JumpCorner.avoid (two_of_break ht) hp hb hx
    obtain ⟨a,i,j,hi,hj,hc⟩ := crosses ht hx
    have hside (k) (h : Relation.ReflTransGen (edge x (t^2)) i k) : x k a < 1/2 := by
      induction h with
      | refl => linarith
      | @tail u v _ he ih =>
        by_contra! hv
        have hu' := hg u a
        have hv' := hg v a
        rw [abs_of_neg (sub_neg.mpr ih)] at hu'
        rw [abs_of_nonneg (sub_nonneg.mpr hv)] at hv'
        have hxy := PiLp.norm_apply_le (x u-x v) a
        have hlen := (sq_eq_sq₀ (norm_nonneg _) hp.le).mp he.2
        rw [Real.norm_eq_abs,PiLp.sub_apply,hlen,abs_le] at hxy
        linarith only [hu',hv',hxy.1]
    linarith only [hside j hc,hj]
  have hbox (k) := inside_iff.mpr (hx.1.2 k)
  have hd (k l) (he : k ≠ l) : t ≤ ‖x k-x l‖ := by
    nlinarith [hx.1.1 _ _ he,norm_nonneg (x k-x l)]
  simpa using upper_scale hp hbox hd

theorem sparse_midpoint (hn : 2 ≤ n) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b * Real.sqrt n ≤ 1/100) :
    2*value n ((a+b)/2) ≤ value n a + value n b := by
  have hp := ha.trans hab
  apply midpoint hn ha hab ⟨2*b,by linarith,JumpCorner.room hp hb⟩
  exact Set.disjoint_left.mpr fun _ h he => (break_window he).1.not_ge
    ((mul_le_mul_of_nonneg_right h.2.le (Real.sqrt_nonneg n)).trans hb)

end Separation.Square.Jump
