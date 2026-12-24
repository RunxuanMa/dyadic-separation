import Separation.LocalPaths

/-! # A uniform bound on the length of every sufficiently short joining path
constructed by descent. Length is bounded on all ordered subdivisions. -/
noncomputable section
namespace Separation.Geometry
open Filter Topology Set

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype V] [Fintype F] {n : F → E} {b : F → ℝ} {s : ℝ}

/-- A rectifiable path from a nearby feasible tuple to the base tuple.
The universal sum bound includes all finite subdivisions of its time interval. -/
theorem local_length (hc : IsCompact (Level (V := V) n b s 0)) (x : V → E) :
    ∀ᶠ y in 𝓝 x, y ∈ Level n b s 0 →
      ∃ t : ℝ, 0 ≤ t ∧ ∃ f : ℝ → V → E, Continuous f ∧ f 0 = y ∧ f t = x ∧
        (∀ u, f u ∈ Level n b s 0) ∧ ∀ a : ℕ → ℝ, Monotone a → ∀ m : ℕ,
          0 ≤ a 0 → a m ≤ t →
          ∑ i ∈ Finset.range m, dist (f (a i)) (f (a (i+1))) ≤ 3 * dist y x := by
  obtain ⟨r,hr,hf⟩ := Metric.eventually_nhds_iff.mp (inward_secant x n b s)
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy hm
  obtain ⟨t,ht,f,hg,h0,hs,he⟩ := Descent.timed_join (x := x) hc hm (by
    intro z hz hd hl
    obtain ⟨u,hu,hv⟩ := hf (hl.trans_lt hy) hd
    exact descent_step hz hd hu hv)
  have hl : LipschitzWith 3 f := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    norm_num
    rcases le_total a b with h|h
    · rw [dist_comm a b,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
      exact hs _ _ h
    rw [dist_comm (f a),Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hs _ _ h
  refine ⟨t,ht.1,f,hl.continuous,h0,he,hg,?_⟩
  intro a ha m h₁ h₂
  calc
    _ ≤ ∑ i ∈ Finset.range m, 3 * (a (i+1) - a i) :=
      Finset.sum_le_sum (fun i _ => hs _ _ (ha (Nat.le_succ i)))
    _ = 3 * (a m - a 0) := by rw [← Finset.mul_sum,Finset.sum_range_sub]
    _ ≤ _ := by linarith [ht.2]

end Separation.Geometry
