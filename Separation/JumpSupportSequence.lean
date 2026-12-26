import Separation.JumpSupport

/-! # A sparsity test using only turns supported over the entire band -/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Filter Set Topology

variable {ρ a b c B d u v : ℝ} {N : ℕ → ℕ}

theorem SupportBand.jumps_in_window (hb : SupportBand ρ a b c B d) (hn : StrictMono N)
    (hu : a ≤ u) (huv : u < v) (hv : v ≤ b)
    (hs : ∀ᶠ k : ℕ in atTop, turnCost (N k) (supportZone ρ (N k) a b u v) B ≤
      c/4*(v-u)*root (N k)) :
    ∀ᶠ k : ℕ in atTop, let W := supportZone ρ (N k) a b u v
    c/2*(v-u)*root (N k) ≤ ((eventsOn (N k) W).card:ℝ) ∧
    ∀ t ∈ eventsOn (N k) W, Rich (N k) t d := by
  have hc := hb.rate
  have hl := sub_pos.mpr huv
  have ht := (root_top.comp hn.tendsto_atTop).eventually
    (eventually_ge_atTop (1/(c/4*(v-u))))
  filter_upwards [hs,hn.tendsto_atTop.eventually hb.large,ht] with k h hh hbig
  obtain ⟨he,hg⟩ := hh u v hu huv hv
  refine ⟨?_,hg⟩
  have he' : 1 ≤ root (N k)*(c/4*(v-u)) := (div_le_iff₀ (by positivity)).mp hbig
  linarith only [h,he,he']

theorem SupportBand.jumps_tendsto (hb : SupportBand ρ a b c B d) (hn : StrictMono N)
    (hu : a ≤ u) (huv : u < v) (hv : v ≤ b)
    (hs : ∀ᶠ k : ℕ in atTop, turnCost (N k) (supportZone ρ (N k) a b u v) B ≤
      c/4*(v-u)*root (N k)) :
    Tendsto (fun k => J (N k)) atTop atTop := by
  have hc := hb.rate
  have hl := sub_pos.mpr huv
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [hb.jumps_in_window hn hu huv hv hs,(root_top.comp hn.tendsto_atTop).eventually
      (eventually_ge_atTop ((m:ℝ)/(c/2*(v-u))))] with k h hbig
  have he : (m:ℝ) ≤ root (N k)*(c/2*(v-u)) := (div_le_iff₀ (by positivity)).mp hbig
  have hi : (m:ℝ) ≤ (eventsOn (N k) (supportZone ρ (N k) a b u v)).card :=
    by linarith only [he,h.1]
  exact le_trans (by exact_mod_cast hi) (event_count_le _ _)

/-- If J is bounded, continuous turns have a lower density on every
interval of length at least a constant times n^(-1/4). -/
theorem SupportBand.bounded_forces_turns {ρ a b c B d : ℝ} (h : SupportBand ρ a b c B d)
    {M : ℕ} (hJ : ∀ n, J n ≤ M) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      2*((M:ℝ)+1) ≤ c*(v-u)*root n →
      c/2*(v-u)*root n ≤ turnCost n (supportZone ρ n a b u v) B := by
  filter_upwards [h.large] with n h'
  intro u v hu huv hv hl
  have he : ((eventsOn n (supportZone ρ n a b u v)).card:ℝ) ≤ M := by
    exact_mod_cast (event_count_le n _).trans (hJ n)
  linarith only [(h' u v hu huv hv).1,he,hl]

end Separation.Square.Jump
