import Mix

/-! A discrete energy identity gives mixing against the actual cost above its minimum. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter Finset

variable {j : ℕ}

lemma sum_energy {w : ℤ → ℝ} (hp : Cyclic (P j) w) (r : ℤ) :
    ∑ i ∈ residues (P j), (w (i+r)-w i)^2 =
    ∑ i ∈ residues (P j), w i * (2*w i - w (i+r) - w (i-r)) := by
  let aux (i : ℤ) := w i^2 - w i*w (i-r)
  have hh : Cyclic (P j) aux := by
    intro i l hi
    unfold aux
    rw [hp _ _ hi,hp (i-r) (l-r) (by rwa [sub_sub_sub_cancel_right])]
  have h (i : ℤ) : (w (i+r)-w i)^2 =
      w i * (2*w i - w (i+r) - w (i-r)) + (aux (i+r)-aux i) := by
    unfold aux; rw [add_sub_cancel_right]; ring
  simp only [h,sum_add_distrib,sum_sub_distrib,sum_shift (p_pos j) hh,sub_self,add_zero]

lemma horizontal_energy (hj : 3 ≤ j) (p : Params j) :
    ∑ i ∈ residues (P j), (aboveMin p (i+X j) - aboveMin p i)^2 ≤
    100000 * ((P j:ℝ)*depth p) := by
  rw [sum_energy (aboveMin_cyclic p),← depth_total hj,mul_comm (100000:ℝ),sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (aboveMin_nn _ _)
  unfold aboveMin
  linarith [(abs_le.mp (cost_second_abs hj p i)).1]

lemma drift_le (hj : 3 ≤ j) (p : Params j) {η : ℝ} :
    200000*η*phaseDrift j (aboveMin p) (X j) ≤
      η^2*(100000*((P j:ℝ)*depth p)) + (P j:ℝ)*100000^2 := by
  have hh (x : ℝ) : 200000*η*|x| ≤ η^2*x^2+100000^2 := by
    have h := sq_nonneg (η*|x|-100000)
    rw [sub_sq,mul_pow,sq_abs] at h
    linarith
  have h := sum_le_sum (s := residues (P j)) (fun i _ => hh (aboveMin p (i+X j)-aboveMin p i))
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,nsmul_eq_mul,res_card (p_pos j)] at h
  unfold phaseDrift
  linarith [mul_le_mul_of_nonneg_left (horizontal_energy hj p) (sq_nonneg η)]

theorem drift_small {η : ℝ} (he : 0 < η) : ∀ᶠ j in atTop, ∀ p : Params j,
    phaseDrift j (aboveMin p) (X j) ≤ η * ((P j:ℝ)*depth p) := by
  filter_upwards [eventually_ge_atTop 3,depth_grows (100000/η^2)] with j hj h
  intro p
  have hh := (div_le_iff₀ (sq_pos_of_pos he)).mp (h p)
  have hp := show (0:ℝ) < P j by exact_mod_cast p_pos j
  apply le_of_mul_le_mul_left _ he
  linarith [drift_le hj p (η := η),mul_le_mul_of_nonneg_right hh hp.le]

theorem weighted_mix {ε : ℝ} (he : 0 < ε) : ∀ᶠ j in atTop, ∀ p : Params j,
    MixedAt j (aboveMin p) ((P j:ℝ)*depth p) ε := by
  obtain ⟨η,hη,h⟩ := mix_eventually he
  filter_upwards [eventually_ge_atTop 3,h,drift_small hη] with j hj hh hd
  intro p
  exact hh (X j) (X j) _ _ (.inr ⟨rfl,rfl⟩) (aboveMin_nn p) (aboveMin_cyclic p)
    (depth_total hj p).le (hd p)

end Separation.Square.InfiniteJumps.Grid
