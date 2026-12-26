import Pulse

/-! The integer labels give one-sided bounds on the combined corner pulse. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

def jumpDiff (h m a : ℤ) := (a-m-1)%h - (-a-m-1)%h

lemma jump_generic {h a i : ℤ} (hl : 0 < 2*a-h*i) (hu : 2*a-h*i < h) (m : ℤ) :
    jumpDiff h m a ≤ 2*a-h*i := by
  have hr := remainder_step hl hu (-a-m-1)
  rw [show -a-m-1+(2*a-h*i)=a-m-1+h*(-i) by ring,Int.add_mul_emod_self_left] at hr
  unfold jumpDiff; omega

lemma jump_special {h a m i : ℤ} (q : ℤ)
    (hl : 0 ≤ a-(m-h*q)-1) (hu : a-(m-h*q)-1 < h)
    (h₁ : 0 ≤ -a-(m-h*q)-1+h*i) (h₂ : -a-(m-h*q)-1+h*i < h) :
    jumpDiff h m a = 2*a-h*i := by
  unfold jumpDiff
  have he : a-m-1 = a-(m-h*q)-1+h*(-q) := by ring
  have he' : -a-m-1 = -a-(m-h*q)-1+h*i+h*(-q-i) := by ring
  rw [he,he',Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt hl hu,Int.emod_eq_of_lt h₁ h₂]
  ring

variable {j : ℕ} {m d : ℤ}

lemma jump_label (hj : 3 ≤ j) (hd : Label (P j) (X j) m d) :
    jumpDiff (P j/2) m (X j) + 2*jumpDiff (P j/2) m (hor j) ≤ 4*X j-P j/2*d := by
  have hr : 27518078*P j < 100000000*X j ∧ 100000000*X j < 27518080*P j :=
    ratio_bounds hj
  have hp := (geom_bounds hj).2.2
  have he := twice_half j
  have hh := twice_hor j
  have h₁ := jump_generic (a := X j) (h := P j/2) (i := 1) (by linarith) (by linarith) m
  have h₂ := jump_generic (a := hor j) (h := P j/2) (i := 0) (by linarith) (by linarith) m
  rcases hd with rfl|⟨q,hq⟩
  · linarith
  have h' := congrArg (fun c => q*c) he
  dsimp at h'
  dsimp only at hq
  rcases hq with ⟨rfl,ha,hb⟩|⟨rfl,ha,hb⟩
  · have h₃ := jump_special (a := hor j) (m := m) (h := P j/2) (i := 1) q
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · have h₃ := jump_special (a := X j) (m := m) (h := P j/2) (i := 2) q
      (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

lemma wave_diff (j : ℕ) (m a : ℤ) :
    wave j (a-m)-wave j (-a-m) = 2*(jumpDiff (P j/2) m a:ℝ)*rate j := by
  unfold wave tooth jumpDiff
  push_cast
  ring

theorem pulse_le (hj : 3 ≤ j) (hd : Label (P j) (X j) m d) :
    pulse j m ≤ 22015/10000 - (d:ℝ) := by
  have ht : (jumpDiff (P j/2) m (X j):ℝ) + 2*jumpDiff (P j/2) m (hor j)
      ≤ 4*X j - ((P j/2:ℤ):ℝ)*d := by exact_mod_cast jump_label hj hd
  have hh : 2*((P j/2:ℤ):ℝ) = P j := by exact_mod_cast twice_half j
  have hz : 100000000*(X j:ℝ) < 27518080*P j := by
    exact_mod_cast (ratio_bounds hj).2
  have hu := mul_lt_mul_of_pos_right hz (rate_range hj).1
  have he := congrArg (fun c => c*(d:ℝ)) (mul_rate hj)
  have he' := congrArg (fun c => c*(d:ℝ)*rate j) hh
  dsimp at he he'
  rw [pulse,wave_diff,wave_diff]
  linarith [mul_le_mul_of_nonneg_right ht (rate_range hj).1.le,mul_rate hj]

end Separation.Square.InfiniteJumps.Grid
