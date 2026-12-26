import RowSign

/-! Uniform negligible negative variation on low windows relative to every clipping height. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

theorem lowNeg_long (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (B : ℝ) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D M : ℝ),
    Scale p B f b s D → D ≤ M →
    phaseMass j (lowNeg s (truncRem p f b s M) (X j)) ≤ ε*M*P j := by
  let δ := ε^2/500
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨η,hη,hmix⟩ := mix_eventually hd
  filter_upwards [hmix,walls_small hd,absorb_period 72 hη] with j hx hw hd'
  intro p B f b s D M h hm
  let g := lowNeg s (truncRem p f b s M) (X j)
  have hp := real_period j
  have hn := h.nn.trans hm
  have hg : ∀ i, 0 ≤ g i := fun _ => deficit_nn _
  have hb : Cyclic (P j) g := lowNeg_per _ (h.trunc_per M) _
  have hv : phaseTV j g ≤ 72*M := (h.limited hm).neg_variation _ _
  have hs : phaseMass j g ≤ 2*M*P j := by
    apply (sum_le_card_nsmul _ _ (2*M) (fun i _ =>
      (deficit_le _).trans ((h.limited hm).ld_cap s (X j) i))).trans
    rw [nsmul_eq_mul,res_card (p_pos j),mul_comm]
  have hr : phaseDrift j g 1 ≤ η*(2*M*P j) := by
    apply hv.trans
    linarith [mul_le_mul_of_nonneg_right hd' hn,show 0 ≤ η*M*P j by positivity]
  have ha := (abs_le.mp (hx 1 (Y j) g _ (.inl ⟨rfl,rfl⟩) hg hb hs hr g hb)).1
  have hq : ∑ i ∈ residues (P j), g i * g (Y j*i) ≤ 4*M^2*wallCount j := by
    apply (sum_le_sum (fun i _ => h.neg_product hm i)).trans
    rw [← mul_sum,sum_add_distrib]; exact le_rfl
  have hq' := hq.trans (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 4*M^2))
  have hu := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ δ*P j*(2*M*P j))
  have hl := mul_le_mul_of_nonneg_left hq' hp.le
  have hz : 0 ≤ phaseMass j g := sum_nonneg fun _ _ => hg _
  change phaseMass j g ≤ ε*M*P j
  rw [← sq_le_sq₀ hz (by positivity)]
  unfold δ at ha hu hl
  linarith [sq_nonneg (ε*M*(P j:ℝ))]

theorem lowNeg_small (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ (p : Params j) (B : ℝ) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D M : ℝ),
    Scale p B f b s D → D ≤ M →
    phaseMass j (lowNeg s (truncRem p f b s M) (Y j)) ≤ ε*M*P j := by
  have hd : 0 < ε/2 := by positivity
  filter_upwards [lowNeg_long hd,absorb_period 36 hd] with j hl hh
  intro p B f b s D M h hm
  apply ((h.limited hm).neg_widen s).trans
  linarith [hl p B f b s D M h hm,mul_le_mul_of_nonneg_right hh (h.nn.trans hm)]

end Separation.Square.InfiniteJumps.Grid
