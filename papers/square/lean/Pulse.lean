import Corner

/-! The exact ramp expression after combining the sixteen boundary evaluations. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

variable {j : ℕ} {m : ℤ}

lemma corner_residue (hj : 3 ≤ j) (hm : Safe j m 40) (a : ℤ) :
    2 ≤ (hor j*a-m-1)%(P j/2) := by
  let t := hor j*a-m-1
  let h := P j/2
  have hz : 0 < h := by have := geom_bounds hj; unfold h; omega
  have hh : h = W j * V j := period_area j
  have he : m-((L j:ℤ)*a - W j*(t/h))*V j = -(t%h)-1 := by
    have hr : t%h+(W j*V j)*(t/h) = t := by
      rw [← hh]; exact Int.emod_add_mul_ediv _ _
    have ht : t = (L j:ℤ)*V j*a-m-1 := rfl
    linarith
  have ht := hm.2 ((L j:ℤ)*a - W j*(t/h))
  rw [he,le_abs] at ht
  change 2 ≤ t%h
  have := Int.emod_nonneg t hz.ne'
  omega

lemma corner_wave (hj : 3 ≤ j) (hm : Safe j m 40) (t : ℤ) {u : ℤ}
    (hu : -2 ≤ u) (hu' : u ≤ 0) :
    wave j (phase j t u-m) =
      wave j (hor j*(t-u)-m) + 2*(u:ℝ)*rate j := by
  have he : phase j t u = hor j*(t-u)+u := by
    have h := congrArg (fun c => c*u) (transition j)
    dsimp at h
    unfold phase hor; linarith
  let r := hor j*(t-u)-m-1
  have h₁ : 2 ≤ r%(P j/2) := corner_residue hj hm _
  have h₂ := Int.emod_lt_of_pos r (show 0 < P j/2 by have := geom_bounds hj; omega)
  have hr := Int.emod_add_mul_ediv r (P j/2)
  have ha : (phase j t u-m-1)%(P j/2) = r%(P j/2)+u := by
    rw [show phase j t u-m-1 = (r%(P j/2)+u)+P j/2*(r/(P j/2)) by
      rw [he]; unfold r at *; linarith,Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (by omega) (by omega)]
  have hh : tooth (P j/2) (phase j t u-m-1) = tooth (P j/2) (hor j*(t-u)-m-1)-2*u := by
    unfold tooth
    rw [ha]; unfold r; ring
  unfold wave
  rw [hh,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]; ring

def pulse (j : ℕ) (m : ℤ) :=
  wave j (X j-m) - wave j (-X j-m) + 2*(wave j (hor j-m) - wave j (-hor j-m))

set_option maxHeartbeats 1000000 in
theorem corner_exact (hj : 3 ≤ j) (hm : Safe j m 40) (b : ℝ) :
    cornerMain j b m = cornerScale j b * pulse j m - 16 * mass (W j) (V j) * rate j := by
  have h₂ (t : ℤ) := corner_wave hj hm t (by decide : (-2:ℤ) ≤ -2) (by decide)
  have h₁ (t : ℤ) := corner_wave hj hm t (by decide : (-2:ℤ) ≤ -1) (by decide)
  have h₀ (t : ℤ) := corner_wave hj hm t (by decide : (-2:ℤ) ≤ 0) (by decide)
  simp only [cornerMain,cornersOp,h₂,h₁,h₀,ideal,orient,Bool.false_eq_true,if_true,if_false,
    cornerScale,pulse,← twice_hor]
  ring_nf

end Separation.Square.InfiniteJumps.Grid
