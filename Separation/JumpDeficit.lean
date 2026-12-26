import Separation.JumpDistribution
import Separation.JumpWindows

/-! # Detecting jumps through a deficit of continuous support

A deficient interval can move and shrink. Its length times the fourth
root must tend to infinity to force divergence along the given sequence.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Filter Set Topology

namespace Distribution
variable {ρ A D a b c M u v : ℝ} {N : ℕ → ℕ} {U V : ℕ → ℝ}
variable (h : Distribution ρ A D a b c M)
include h

theorem local_estimate :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      (c*(v-u) - turnMass ρ n A D u v)*root n ≤
        (((eventsOn n (spacingWindow ρ n u v)).card:ℝ)+1)*M ∧
      turnMass ρ n A D u v ≤ M*((v-u)+1/root n) := by
  filter_upwards [h.large,eventually_gt_atTop 0] with n hn hn'
  intro u v hu huv hv
  have hr : 0 < root n := by unfold root;positivity
  obtain ⟨hp,_,he,hl,hr'⟩ := hn u v hu huv hv
  constructor
  · rw [← le_div_iff₀ hr,add_mul,one_mul,add_div,mul_div_assoc]
    linarith only [he,hl]
  linarith only [hp,hr']

theorem bounded_forces_density {m : ℕ} (hJ : ∀ n, J n ≤ m) :
    ∀ᶠ n : ℕ in atTop, ∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      c*(v-u) - ((m:ℝ)+1)*M/root n ≤ turnMass ρ n A D u v ∧
      turnMass ρ n A D u v ≤ M*((v-u)+1/root n) := by
  filter_upwards [h.local_estimate,eventually_gt_atTop 0] with n hn hn'
  intro u v hu huv hv
  obtain ⟨hl,hr⟩ := hn u v hu huv hv
  have hi : ((eventsOn n (spacingWindow ρ n u v)).card:ℝ) ≤ m :=
    by exact_mod_cast (event_count_le n _).trans (hJ n)
  refine ⟨?_,hr⟩
  rw [sub_le_comm,le_div_iff₀ (by unfold root;positivity)]
  exact hl.trans (mul_le_mul_of_nonneg_right (by linarith) h.upper.le)

theorem moving_deficit (hn : StrictMono N)
    (hW : ∀ᶠ k in atTop, a ≤ U k ∧ U k < V k ∧ V k ≤ b ∧
      turnMass ρ (N k) A D (U k) (V k) ≤ c/2*(V k-U k)) :
    ∀ᶠ k in atTop, c/2*(V k-U k)*root (N k) ≤
      (((eventsOn (N k) (spacingWindow ρ (N k) (U k) (V k))).card:ℝ)+1)*M := by
  filter_upwards [hW,hn.tendsto_atTop.eventually h.local_estimate] with k hk he
  obtain ⟨hu,huv,hv,hq⟩ := hk
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hq])
    (by unfold root; positivity)) (he _ _ hu huv hv).1

theorem moving_jumps (hn : StrictMono N)
    (hW : ∀ᶠ k in atTop, a ≤ U k ∧ U k < V k ∧ V k ≤ b ∧
      turnMass ρ (N k) A D (U k) (V k) ≤ c/2*(V k-U k))
    (hL : Tendsto (fun k => (V k-U k)*root (N k)) atTop atTop) :
    Tendsto (fun k => J (N k)) atTop atTop := by
  have hc := h.rate
  have hM := h.upper
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [h.moving_deficit hn hW,hL.eventually
    (eventually_ge_atTop (((m:ℝ)+1)*M/(c/2)))] with k he hl
  have hi : (m:ℝ) ≤ (eventsOn (N k) (spacingWindow ρ (N k) (U k) (V k))).card := by
    apply le_of_mul_le_mul_right _ hM
    linarith only [he,(div_le_iff₀ (by positivity)).mp hl]
  exact le_trans (by exact_mod_cast hi) (event_count_le _ _)

theorem fixed_jumps (hn : StrictMono N) (hu : a ≤ u) (huv : u < v) (hv : v ≤ b)
    (hW : ∀ᶠ k in atTop, turnMass ρ (N k) A D u v ≤ c/2*(v-u)) :
    Tendsto (fun k => J (N k)) atTop atTop := by
  refine h.moving_jumps (U := fun _ => u) (V := fun _ => v) hn
    (hW.mono fun _ hk => ⟨hu,huv,hv,hk⟩) ?_
  refine tendsto_atTop.mpr fun m => ?_
  filter_upwards [(root_top.comp hn.tendsto_atTop).eventually
    (eventually_ge_atTop (m/(v-u)))] with k hk
  exact (div_le_iff₀' (sub_pos.mpr huv)).mp hk

end Distribution
end Separation.Square.Jump
