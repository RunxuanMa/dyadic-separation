import Separation.JumpApprox
import Separation.JumpUniformGap
import Separation.JumpGridConstants

/-! # The combined lower bound in the unit square

There are no analytic hypotheses or imported numerical tables left to
supply. The grid size depends on n. All windows below use one common
calibration of the spacing and the original, unscaled definitions of the
two types of singularities.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpWeights JumpConcavity JumpMesh Set Filter Topology

/-- One dense-end interval and one curvature work for all sufficiently
large auxiliary grids. No comparison of the optimizers at different n. -/
theorem benchmark_bend :
    ∃ s₀ κ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ 0 < κ ∧
      ∀ᶠ n : ℕ in atTop, ∀ a b, s₀ < a → b < 1 → Bend (fun s => benchmark n (s^2)/s^4) a b κ := by
  have hs : (20:ℝ)*(53/100)-28*(38/100)+8*(2*(1/1000)) < 0 := by norm_num
  obtain ⟨s₀,k,h₀,h₁,hk,hc⟩ := dense_uniform denseStart_lt hs
  refine ⟨s₀,k,h₀,h₁,hk,?_⟩
  filter_upwards [eventually_ge_atTop 125000000] with n hn
  have h8 : 1000000000 ≤ 8*n := by omega
  obtain ⟨hD,hU⟩ := grid_constants (show 0 < n by omega)
  obtain ⟨hconc,hfull,hend⟩ := grid_inputs h8 (by linarith only [hU]) hD hU
  intro a b ha hb
  exact fun s w hw hl hr => hc (benchmark n) hconc hfull hend s w hw
    (ha.trans_le hl) (hr.trans_lt hb)

/-- The count grows even when confined to any one fixed nontrivial open
window inside a common dense regime. -/
theorem local_growth :
    ∃ ρ s₀ : ℝ, Density ρ ∧ 0 < s₀ ∧ s₀ < 1 ∧
      ∀ a b, s₀ < a → a < b → b < 1 →
        Growth (fun n => (observed n (step ρ n) a b).ncard) ∧
        Growth (fun n => J n + K n) := by
  obtain ⟨ρ,hd⟩ := density_exists
  obtain ⟨s₀,k,h₀,h₁,hk,hc⟩ := benchmark_bend
  exact ⟨ρ,s₀,hd,h₀,h₁,fun a b ha hab hb =>
    observed_rate hd (h₀.trans ha) hab hb hk (hc.mono fun _ h => h a b ha hb)⟩

theorem combined_growth : Growth (fun n => J n + K n) := by
  obtain ⟨_,_,_,_,h₁,hw⟩ := local_growth
  obtain ⟨a,ha,ha'⟩ := exists_between h₁
  obtain ⟨b,hb,hb'⟩ := exists_between ha'
  exact (hw a b ha hb hb').2

/-- Theorem 6. J counts distinct interior spacings with an actual drop.
K counts continuous downward turns, including right slope minus infinity. -/
theorem combined_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * (n:ℝ)^((1:ℝ)/4) ≤ (J n:ℝ) + K n := by
  obtain ⟨c,hc,he⟩ := combined_growth
  refine ⟨c,hc,?_⟩
  simpa only [Nat.cast_add] using eventually_atTop.1 he

theorem max_diverges : Tendsto (fun n => max (J n) (K n)) atTop atTop :=
  (growth_max combined_growth).tends

theorem unbounded_or : (∀ m, ∃ n, m < J n) ∨ (∀ m, ∃ n, m < K n) :=
  unbounded_alternative combined_growth

/-- A conditional implication for J, separate from the unconditional bound. -/
theorem sparse_turns_suffice
    (hk : ∀ δ : ℝ, 0 < δ → ∃ᶠ n : ℕ in atTop, (K n:ℝ) ≤ δ * (n:ℝ)^((1:ℝ)/4)) :
    (∀ m, ∃ n ≥ m, m < J n) ∧ {n | ∃ t, Event n t}.Infinite :=
  jumps_of_sparse_turns combined_growth (by simpa only [root_eq] using hk)

end Separation.Square.Jump
