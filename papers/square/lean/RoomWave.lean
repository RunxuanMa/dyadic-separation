import Ramp

/-! An explicit finite construction with separation parameter 11. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

/-- A rational tilt and a total jump just below 1/z. -/
def bigTilt : ℝ := 229/25
def bigWave (j : ℕ) (m : ℤ) := (181/50) * saw j m

variable {j : ℕ}

lemma big_inc (j : ℕ) (m r : ℤ) :
    inc (bigWave j) m r = (181/50)*inc (saw j) m r := by unfold inc bigWave; ring

lemma big_bound (hj : 3 ≤ j) (m : ℤ) : |bigWave j m| ≤ 2 := by
  unfold bigWave
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 181/50)]
  linarith [saw_bound hj m]

lemma base_nonneg (hj : 3 ≤ j) {x u : ℝ} (hx : u ≤ (P j:ℝ)*(2+x)) :
    u ≤ base j x := by
  have hc : 0 < C j := by linarith [(C_range hj).1]
  unfold base
  linarith [mul_nonneg hc.le (sq_nonneg x)]

lemma big_horizontal (hj : 3 ≤ j) (m n : ℤ) :
    11 ≤ base j (inc (bigWave j) m (X j) + inc (bigWave j) n (X j)) := by
  rw [big_inc,big_inc]
  apply base_nonneg hj
  have hz (a : ℤ) : -(997/1000) ≤ (181/50)*inc (saw j) a (X j) := by
    linarith [saw_horizontal hj a,(z_range hj).2]
  have hp := (sizes hj).2.2
  nlinarith [hz m,hz n]

lemma edge_weak (hj : 3 ≤ j) (x y t : ℝ) :
    ((P j:ℝ)+t)*x - t*y ≤ edge j t x y := by
  have hc : 0 < C j := by linarith [(C_range hj).1]
  unfold edge
  exact le_add_of_nonneg_right (by positivity)

private lemma exceptional (hj : 3 ≤ j) (n : ℤ) :
    11 ≤ edge j bigTilt ((181/50)*(1/2-rate j)) (inc (bigWave j) n (Y j)) := by
  apply le_trans _ (edge_weak hj _ _ _)
  have hy : inc (bigWave j) n (Y j) ≤ 4 := by
    unfold inc
    linarith [(abs_le.mp (big_bound hj (n+Y j))).2,(abs_le.mp (big_bound hj n)).1]
  have hx : 1 ≤ (181/50)*(1/2-rate j) := by linarith [(rate_range hj).2]
  unfold bigTilt
  have hp := (sizes hj).2.2
  nlinarith

lemma edge_floor (hj : 3 ≤ j) {t x y q : ℝ} (ht : -50 ≤ t) (ht' : t ≤ 50)
    (hq : 0 ≤ q) (h₁ : q ≤ (x+y)^2) (h₂ : q ≤ (x-y)^2) :
    (P j + t) * x - t*y + (42218/10000) * (q + 3333/10000*q) ≤ edge j t x y := by
  have hs := (slope_sq_range hj ht ht').1
  have hc := (C_range hj).1
  apply add_le_add le_rfl
  exact mul_le_mul hc.le
    (add_le_add h₁ (mul_le_mul hs.le h₂ hq (sq_nonneg _))) (by positivity) (by linarith)

private lemma ordinary (hj : 3 ≤ j) {y : ℝ}
    (hy : y = (181/50)*(-(Y j * rate j)) ∨ y = (181/50)*(1-Y j * rate j)) :
    11 ≤ edge j bigTilt ((181/50)*(-rate j)) y := by
  have hm : -3621/1000 ≤ ((P j:ℝ)+bigTilt) * ((181/50)*(-rate j)) := by
    unfold bigTilt
    linarith [mul_rate hj,(rate_range hj).1.le,(rate_range hj).2]
  obtain ⟨h₁,h₂⟩ := y_range hj
  obtain ⟨h₃,h₄⟩ := rate_range hj
  have hx : -1/100000 ≤ (181/50)*(-rate j) ∧ (181/50)*(-rate j) ≤ 0 := by
    constructor <;> linarith
  rcases hy with hy|hy
  · have hl : y ≤ -9961/10000 := by linarith
    have h := edge_floor hj (t := bigTilt) (x := (181/50)*(-rate j)) (y := y)
      (q := (996/1000)^2) (by unfold bigTilt; norm_num) (by unfold bigTilt; norm_num)
      (sq_nonneg _) (by nlinarith [hx.2]) (by nlinarith [hx.1])
    unfold bigTilt at *
    linarith
  · have hl : 26231/10000 ≤ y := by linarith
    have hu : y ≤ 2624/1000 := by linarith
    have h := edge_floor hj (t := bigTilt) (x := (181/50)*(-rate j)) (y := y)
      (q := (2623/1000)^2) (by unfold bigTilt; norm_num) (by unfold bigTilt; norm_num)
      (sq_nonneg _) (by nlinarith [hx.1]) (by nlinarith [hx.2])
    unfold bigTilt at *
    linarith

/-- A finite witness of room beyond the four-atom threshold. The exceptional
T-windows occur only on the two slant steps carrying a half jump. -/
theorem big_pattern (hj : 3 ≤ j) : Pattern j bigTilt 11 (bigWave j) := by
  refine ⟨by unfold bigTilt; norm_num, by norm_num, ?_, ?_, ?_, big_horizontal hj, ?_⟩
  · intro x y hd
    unfold bigWave saw
    rw [mid_period hd]
  · intro x
    have hp := (geom_bounds hj).2.2
    unfold bigWave saw
    rw [mid_odd (by omega),Int.cast_neg]
    ring
  · intro x
    linarith [big_bound hj x]
  intro m n hmn
  rw [big_inc]
  rcases saw_alternative hj hmn with h|⟨hx,hy⟩
  · rw [h]
    exact exceptional hj n
  rw [hx,big_inc]
  apply ordinary hj
  exact hy.imp (congrArg ((181/50:ℝ) * ·)) (congrArg ((181/50:ℝ) * ·))

end Separation.Square.InfiniteJumps.Grid
