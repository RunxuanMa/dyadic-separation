import Separation.JumpPotentialStrip

/-! # Uniform strong midpoint convexity of the finite distance potential -/
noncomputable section
namespace Separation.Square.Jump
open Finset
open scoped Classical

private lemma transverse_moment {n : ℕ} {x : Fin n → Plane} {t : ℝ} {d z : Plane}
    (hn : 1000000000000 ≤ n) (ht : 1/100 ≤ t * Real.sqrt n)
    (hx : ∀ i, Inside (x i)) (hd : ∀ i j, i ≠ j → t ≤ ‖x i - x j‖)
    (hz : Inside z) :
    (n:ℝ)/2*((1/10000000)^2*‖d‖^2) ≤ ∑ i, Frame.det d (x i-z)^2 := by
  by_cases hne : d = 0
  · rw [hne,norm_zero]
    simpa using (sum_nonneg (s := univ) (fun i _ => sq_nonneg (Frame.det 0 (x i-z))))
  let S := univ.filter (fun i => |Frame.perp d (x i-z)| ≤ 1/10000000)
  let T := univ \ S
  have hs : (S.card : ℝ) ≤ (n:ℝ)/2 := Frame.strip_bound hn ht hx hd hne hz
  have ht' : (n:ℝ)/2 ≤ T.card := by
    have hc : T.card + S.card = n := by
      rw [show T = univ \ S from rfl, card_sdiff_add_card_eq_card (subset_univ S),
        card_univ,Fintype.card_fin]
    have hc' : (T.card:ℝ) + S.card = n := by exact_mod_cast hc
    linarith only [hc',hs]
  have hb (i : Fin n) (hi : i ∈ T) : (1/10000000)^2*‖d‖^2 ≤ Frame.det d (x i-z)^2 := by
    have hi' : 1/10000000 < |Frame.perp d (x i-z)| :=
      lt_of_not_ge (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i,h⟩))
    have hn' := norm_pos_iff.mpr hne
    rw [Frame.perp, abs_div, abs_of_pos hn',lt_div_iff₀ hn'] at hi'
    rw [← mul_pow, ← sq_abs (Frame.det _ _)]
    exact pow_le_pow_left₀ (by positivity) hi'.le _
  calc
    _ ≤ (T.card:ℝ)*((1/10000000)^2*‖d‖^2) := mul_le_mul_of_nonneg_right ht' (by positivity)
    _ = ∑ _ ∈ T, (1/10000000)^2*‖d‖^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ T, Frame.det d (x i-z)^2 := sum_le_sum hb
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => sq_nonneg _)

/-- A fixed fraction of the sites lie away from the line through y and z.
Their triangle deficits give a uniform quadratic gain. -/
theorem potential_strong {n : ℕ} {x : Fin n → Plane} {t : ℝ} {y z : Plane}
    (hn : 1000000000000 ≤ n) (ht : 1/100 ≤ t * Real.sqrt n)
    (hx : ∀ i, Inside (x i)) (hd : ∀ i j, i ≠ j → t ≤ ‖x i - x j‖)
    (hy : Inside y) (hz : Inside z) :
    U x ((1/2:ℝ) • (y+z)) ≤ (U x y + U x z)/2 - (1/100000000000000000:ℝ)*n*‖y-z‖^2 := by
  have hs := sum_le_sum (s := univ) (fun i _ => Frame.midpoint_gap (hx i) hy hz)
  rw [sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib] at hs
  have hm := transverse_moment (d := y-z) hn ht hx hd hz
  unfold U
  linarith only [hs,hm,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg ‖y-z‖)]

end Separation.Square.Jump
