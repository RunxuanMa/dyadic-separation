import Separation.JumpWindows

/-! # A subsequence criterion for geometrically constrained jumps

Smallness on just one subinterval is enough. Global little-o hypotheses
would force the conclusion on *every* fixed subinterval of the band,
along the original subsequence rather than a further extraction.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Filter Set Topology

variable {ρ a b c B d u v : ℝ} {N : ℕ → ℕ}

theorem Band.jumps_in_window (hb : Band ρ a b c B d) (hn : StrictMono N)
    (hu : a ≤ u) (huv : u < v) (hv : v ≤ b)
    (hs : ∀ᶠ k : ℕ in atTop, turnCost (N k) (spacingWindow ρ (N k) u v) B ≤
      c/4*(v-u)*root (N k)) :
    ∀ᶠ k : ℕ in atTop, let W := spacingWindow ρ (N k) u v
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

theorem Band.jumps_tendsto (hb : Band ρ a b c B d) (hn : StrictMono N)
    (hu : a ≤ u) (huv : u < v) (hv : v ≤ b)
    (hs : ∀ᶠ k : ℕ in atTop, turnCost (N k) (spacingWindow ρ (N k) u v) B ≤
      c/4*(v-u)*root (N k)) :
    Tendsto (fun k => J (N k)) atTop atTop := by
  have hc := hb.rate
  have hl := sub_pos.mpr huv
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [hb.jumps_in_window hn hu huv hv hs,(root_top.comp hn.tendsto_atTop).eventually
      (eventually_ge_atTop ((m:ℝ)/(c/2*(v-u))))] with k h hbig
  have he : (m:ℝ) ≤ root (N k)*(c/2*(v-u)) := (div_le_iff₀ (by positivity)).mp hbig
  have hi : (m:ℝ) ≤ (eventsOn (N k) (spacingWindow ρ (N k) u v)).card :=
    by linarith only [he,h.1]
  exact le_trans (by exact_mod_cast hi) (event_count_le _ _)

/-- The same subsequence appears in both limits. -/
def SmallLosses (N : ℕ → ℕ) :=
  Tendsto (fun k => (V (N k):ℝ)/root (N k)) atTop (𝓝 0) ∧
  Tendsto (fun k => L (N k)/((N k:ℝ)^2*Real.sqrt (N k))) atTop (𝓝 0)

theorem SmallLosses.window {N : ℕ → ℕ} (hs : SmallLosses N) (hn : StrictMono N)
    (hb : Band ρ a b c B d) (huv : u < v) :
    ∀ᶠ k : ℕ in atTop, turnCost (N k) (spacingWindow ρ (N k) u v) B ≤
      c/4*(v-u)*root (N k) := by
  have hB := hb.threshold
  have hc := hb.rate
  have hl := sub_pos.mpr huv
  have ht := hs.1.add (hs.2.div_const B)
  rw [zero_div,add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < c/4*(v-u) by positivity)),
    hn.tendsto_atTop.eventually (eventually_gt_atTop 0)] with k h hk
  refine (turnCost_le hk hB _).trans ?_
  have hr : 0 < root (N k) := by unfold root; positivity
  have hp : 0 < (N k:ℝ) := by positivity
  have heq : ((V (N k):ℝ) + L (N k)/(B*(N k:ℝ)^2*root (N k))) / root (N k)
      = (V (N k):ℝ)/root (N k) + L (N k)/((N k:ℝ)^2*Real.sqrt (N k))/B := by
    rw [add_div,show Real.sqrt (N k) = root (N k)^2 from
      (Real.sq_sqrt (Real.sqrt_nonneg (N k:ℝ))).symm]
    field_simp
  rw [← div_le_iff₀ hr,heq]
  exact le_of_lt h

theorem SmallLosses.every_window (hs : SmallLosses N) (hn : StrictMono N)
    (hb : Band ρ a b c B d) (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    ∀ᶠ k : ℕ in atTop, let W := spacingWindow ρ (N k) u v
    c/2*(v-u)*root (N k) ≤ ((eventsOn (N k) W).card:ℝ) ∧
    ∀ t ∈ eventsOn (N k) W, Rich (N k) t d :=
  hb.jumps_in_window hn hu huv hv (hs.window hn hb huv)

theorem SmallLosses.jumps_tendsto (hs : SmallLosses N) (hn : StrictMono N) :
    Tendsto (fun k => J (N k)) atTop atTop := by
  obtain ⟨_,hd⟩ := density_exists
  obtain ⟨_,_,_,_,_,hb⟩ := band_exists hd
  exact hb.jumps_tendsto hn le_rfl hb.length le_rfl (hs.window hn hb hb.length)

end Separation.Square.Jump
