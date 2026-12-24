import Separation.Main

/-! # Actual one-sided limits and the logarithmic exponent
The jump test uses all old maximizers, while the rate concerns the
best score on the trace. No existence theorem for analytic expansions
enters this file. -/
noncomputable section
namespace Separation

open Filter Topology Set

theorem TwoSided.vanishes {f : ℝ → ℝ} {q : ℝ} (hf : TwoSided f q) (hq : 0 < q) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  have ht (c : ℝ) : Tendsto (fun x : ℝ => c*x^q) (𝓝[>] 0) (𝓝 0) := by
    simpa using (pow_tends_zero hq).const_mul c
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht a) (ht b)
    (h.mono fun _ p => p.1) (h.mono fun _ p => p.2)

theorem TwoSided.logarithmic {f : ℝ → ℝ} {q : ℝ} (hf : TwoSided f q) :
    Tendsto (fun h => Real.log (f h) / Real.log h) (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨a,b,ha,hb,h⟩ := hf
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hi : ∀ᶠ h : ℝ in 𝓝[>] 0, h < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const one_pos
  have bound (c : ℝ) (hc : 0 < c) :
      Tendsto (fun x : ℝ => Real.log (c*x^q) / Real.log x) (𝓝[>] 0) (𝓝 q) := by
    have ht : Tendsto (fun x : ℝ => Real.log c / Real.log x) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero
    have hq : Tendsto (fun x : ℝ => Real.log c / Real.log x + q) (𝓝[>] 0) (𝓝 q) := by
      simpa using ht.add_const q
    refine hq.congr' ?_
    filter_upwards [hp,hi] with x hx hx'
    rw [Real.log_mul hc.ne' (Real.rpow_pos_of_pos hx q).ne',
      Real.log_rpow hx,add_div,mul_div_cancel_right₀ q (Real.log_neg hx hx').ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (bound b hb) (bound a ha) ?_ ?_
  · filter_upwards [hp,hi,h] with x hx hx' hlim
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right
      (Real.log_le_log (lt_of_lt_of_le (by positivity) hlim.1) hlim.2)
      (inv_nonpos.mpr (Real.log_neg hx hx').le)
  · filter_upwards [hp,hi,h] with x hx hx' hlim
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (Real.log_le_log (by positivity) hlim.1)
      (inv_nonpos.mpr (Real.log_neg hx hx').le)

namespace Geometry
open Deletion Distance
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ}

/-- The right limit of the ordinary optimal score is the maximum on
the trace. Here the level uses the ordinary argument s+h, squared. -/
theorem trace_limit (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u) :
    Tendsto (fun h => maximumScore T (Level n b (s^2) (2*s*h+h^2)))
      (𝓝[>] 0) (𝓝 (maximumScore T (Trace n b (s^2)))) := by
  have hzero : Tendsto (rightLoss T n b s) (𝓝[>] 0) (𝓝 0) := by
    rcases right_classification ht hw hs hc hroom with hp|hp
    · exact tendsto_const_nhds.congr' (hp.mono fun _ hx => hx.symm)
    · exact hp.2.vanishes (exp_pos _)
  have hi := hzero.const_sub (maximumScore T (Trace n b (s^2)))
  rw [sub_zero] at hi
  refine hi.congr' (Eventually.of_forall fun x => ?_)
  dsimp [rightLoss,deficit]
  ring
/-- The jump criterion at squared spacing s. -/
theorem jump_iff_all_locked (T : Finset (V × V))
    (hc : IsCompact (Level (V := V) n b s 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b s x u) :
    maximumScore T (Trace n b s) < maximumScore T (Level n b s 0) ↔
    ∀ x ∈ Level n b s 0, score T x = maximumScore T (Level n b s 0) →
      core (model x n) (active x n b s) ≠ ∅ := by
  obtain ⟨z,u,hu,hz⟩ := hroom
  have hn := mem_trace_of_positive z n b s hu hz
  obtain ⟨⟨x,hx,hv⟩,hbound⟩ := attained T (isCompact_trace n b s hc) ⟨z,hn⟩
  have hsub := trace_subset_level (V := V) n b s
  constructor
  · intro h y hy hmax hcore
    have hle := hbound y ((mem_trace_iff y n b s).mpr ⟨hy,hcore⟩)
    rw [hmax] at hle
    exact (not_lt_of_ge hle) h
  · intro h
    have hub := (attained T hc ⟨x,hsub hx⟩).2 x (hsub hx)
    rw [← hv]
    exact hub.lt_of_ne fun he => h x (hsub hx) he ((mem_trace_iff x n b s).mp hx).2

/-- Exponent without any input on the existence of a leading power. -/
theorem right_log_order (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u)
    (hact : ∀ x ∈ Winners T n b (s^2), (pairs (active x n b (s^2))).Nonempty) :
    bestDepth T n b (s^2) ≤ Nat.card V - 1 ∧
    Tendsto (fun h => Real.log (rightLoss T n b s h) / Real.log h) (𝓝[>] 0)
      (𝓝 (exponent (bestDepth T n b (s^2)))) := by
  obtain ⟨hb,hr⟩ := squared_dyadic ht hw (sq_pos_of_pos hs) hc hroom hact
  exact ⟨hb,(hr.distance hs (exp_pos _)).logarithmic⟩

end Geometry
end Separation
