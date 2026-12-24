import Separation.Opening
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Transfer of the local opening power to score loss

The gain h is measured in squared separation. The function loss is the
difference between the best score on the right trace and the current score.
An open-set argument in Envelope.lean will remove the locality restriction. -/
noncomputable section
namespace Separation

open Filter Topology
def exponent (k : ℕ) : ℝ := 1 / (↑(2^k : ℕ) : ℝ)
theorem exp_pos (k : ℕ) : 0 < exponent k := by unfold exponent; positivity

theorem exp_anti {k m : ℕ} (hm : k ≤ m) : exponent m ≤ exponent k := by
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hm

theorem root_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ exponent k) ^ (2^k : ℕ) = x := by
  rw [← Real.rpow_mul_natCast hx, exponent, one_div, inv_mul_cancel₀ (by positivity),
    Real.rpow_one]

theorem pow_root {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (x ^ (2^k : ℕ)) ^ exponent k = x := by
  rw [← Real.rpow_natCast_mul hx, exponent, one_div, mul_inv_cancel₀ (by positivity),
    Real.rpow_one]

theorem pow_tends_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun h : ℝ => h ^ q) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have H := ((Real.continuous_rpow_const hq.le).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [Real.zero_rpow hq.ne'] using H

variable {E F I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first clause is an obstruction to every nearby competitor.
The second is a comparison configuration at every sufficiently small h. -/
def LocalRate (ok : E → ℝ → Prop) (loss : E → ℝ) (x : E) (k : ℕ) : Prop :=
  (∃ b : ℝ, 0 < b ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ y, dist y x < δ →
    ∀ h : ℝ, 0 < h → h < δ → ok y h → b * h ^ exponent k ≤ loss y) ∧
  (∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    ∃ y : E, ok y h ∧ loss y ≤ B * h ^ exponent k)

variable {A : I → E →L[ℝ] ℝ} {D : I → E →L[ℝ] F} {B : J → E →L[ℝ] ℝ}
variable {S : Finset I} {W : Finset J} {k : ℕ}

open Contact
theorem Contact.ExactOrder.transfer {ok : E → ℝ → Prop} {loss : E → ℝ} {x : E}
    (order : ExactOrder A D B S W k)
    (chart : ∃ δ : ℝ, 0 < δ ∧ ∀ z h, ‖z‖ < δ → 0 ≤ h → h < δ →
      (Feasible A D B S W z h ↔ ok (x+z) h))
    (lower : ∃ b : ℝ, 0 < b ∧ ∃ η : ℝ, 0 < η ∧ ∀ z, ‖z‖ < η →
      Feasible A D B S W z 0 → b * ‖z‖ ≤ loss (x+z))
    (upper : ∃ L : ℝ, 0 < L ∧ ∃ η : ℝ, 0 < η ∧ ∀ z : E, ‖z‖ < η →
      loss (x+z) ≤ L * ‖z‖) : LocalRate ok loss x k := by
  obtain ⟨δ,hδ,hc⟩ := chart
  obtain ⟨b,hb,η,hη,hl⟩ := lower
  obtain ⟨L,hL,γ,hγ,hu⟩ := upper
  obtain ⟨⟨C,hC,hob⟩,c,hc',r₀,hr₀,hop⟩ := order
  constructor
  · refine ⟨b/C ^ exponent k, div_pos hb (Real.rpow_pos_of_pos hC _),
      min 1 (min δ η), by positivity,?_⟩
    intro y hy h hh hhd hok
    rw [dist_eq_norm] at hy
    obtain ⟨hz1,hzδ,hzη⟩ := (lt_min_iff.mp hy).imp_right lt_min_iff.mp
    have hf := (hc (y-x) h hzδ hh.le (lt_min_iff.mp (lt_min_iff.mp hhd).2).1).mpr
      (by simpa using hok)
    have hz := hl (y-x) hzη ⟨fun i hi => hh.le.trans (hf.1 i hi),hf.2⟩
    rw [add_sub_cancel] at hz
    have hx := Real.rpow_le_rpow hh.le (hob (y-x) h hz1.le hh.le hf) (exp_pos k).le
    rw [Real.mul_rpow hC.le (by positivity),pow_root (norm_nonneg _)] at hx
    calc
      _ ≤ b / C ^ exponent k * (C ^ exponent k * ‖y-x‖) :=
        mul_le_mul_of_nonneg_left hx (div_pos hb (Real.rpow_pos_of_pos hC _)).le
      _ = b * ‖y-x‖ := by
        rw [← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hC _).ne']
      _ ≤ _ := hz
  · refine ⟨L/c^exponent k,div_pos hL (Real.rpow_pos_of_pos hc' _),?_⟩
    have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    have hi : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have ht : Tendsto (fun h : ℝ => (h/c)^exponent k) (𝓝[>] 0) (𝓝 0) := by
      have hz : Tendsto (fun h : ℝ => h/c) (𝓝[>] 0) (𝓝 0) := by
        simpa using hi.div_const c
      simpa only [Real.zero_rpow (exp_pos k).ne'] using
        hz.rpow_const (p := exponent k) (.inr (exp_pos k).le)
    filter_upwards [hp,hi.eventually_lt_const hδ,ht.eventually_lt_const hr₀,
      ht.eventually_lt_const hδ,ht.eventually_lt_const hγ] with h hh hd hr hd' hg
    obtain ⟨z,hz,hf⟩ := hop _ (Real.rpow_pos_of_pos (div_pos hh hc') _) hr
    rw [root_pow (div_pos hh hc').le, mul_div_cancel₀ _ hc'.ne'] at hf
    refine ⟨x+z,(hc z h (hz.trans_lt hd') hh.le hd).mp hf,?_⟩
    calc
      _ ≤ L * ‖z‖ := hu z (hz.trans_lt hg)
      _ ≤ L * (h/c)^exponent k := mul_le_mul_of_nonneg_left hz hL.le
      _ = _ := by rw [Real.div_rpow hh.le hc'.le]; ring

end Separation
