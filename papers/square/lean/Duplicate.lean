import Ramp

/-! Duplicating one reflected pair of jumps at half a period. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

/-- The sawtooth is sampled at the middle of each mesh interval. -/
def tooth (h x : ℤ) := h - 1 - 2*(x%h)
def teeth (h l x : ℤ) := tooth h (x-l-1) + tooth h (x+l)

lemma tooth_odd {h : ℤ} (hh : 0 < h) (x : ℤ) :
    tooth h (-1-x) = -tooth h x := by
  have he : (-1-x)%h = h-1-x%h := by
    have ha := Int.emod_nonneg x hh.ne'
    have hb := Int.emod_lt_of_pos x hh
    have hn := Int.emod_add_mul_ediv x h
    rw [show -1-x = (h-1-x%h) + h*(-(x/h)-1) by linarith,
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
  unfold tooth
  omega

lemma teeth_odd {h : ℤ} (hh : 0 < h) (l x : ℤ) : teeth h l (-x) = -teeth h l x := by
  unfold teeth
  rw [show -x-l-1 = -1-(x+l) by ring, show -x+l = -1-(x-l-1) by ring,
    tooth_odd hh, tooth_odd hh]
  ring

lemma teeth_size {h : ℤ} (hh : 0 < h) (l x : ℤ) :
    -(2*h) ≤ teeth h l x ∧ teeth h l x ≤ 2*h := by
  have a := Int.emod_nonneg (x-l-1) hh.ne'
  have b := Int.emod_lt_of_pos (x-l-1) hh
  have c := Int.emod_nonneg (x+l) hh.ne'
  have d := Int.emod_lt_of_pos (x+l) hh
  unfold teeth tooth
  omega

lemma teeth_period {h l x y : ℤ} (he : 2*h ∣ x-y) : teeth h l x = teeth h l y := by
  have hd : h ∣ x-y := dvd_trans (dvd_mul_left h 2) he
  have ha : (x-l-1)%h = (y-l-1)%h :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (by rw [show x-l-1-(y-l-1) = x-y by ring]; exact Int.emod_eq_zero_of_dvd hd)
  have hb : (x+l)%h = (y+l)%h :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (by rw [show x+l-(y+l) = x-y by ring]; exact Int.emod_eq_zero_of_dvd hd)
  unfold teeth tooth
  rw [ha,hb]

lemma residue_gap {p z l : ℤ} (hd : Duplicate p z l) (x : ℤ) :
    let d := (x+l)%(p/2) - (x-l-1)%(p/2)
    (0 < d ∧ p/2-(z-1) < d) ∨ (d < 0 ∧ d < z-1-p/2) := by
  obtain ⟨r,g,hg,h₀,h₁,h₂,h₃⟩ := hd
  have hm : (x+l)%(p/2) = (x-l-1+g)%(p/2) := by
    rw [show x+l = x-l-1+g+r*(p/2) by linarith,Int.add_mul_emod_self_right]
  have hc := remainder_step h₀ (show g < p/2 by omega) (x-l-1)
  dsimp only
  omega

lemma teeth_diff (h r : ℤ) (l x : ℤ) :
    teeth h l (x+r) - teeth h l x =
      -2 * (((x-l-1+r)%h - (x-l-1)%h) + ((x+l+r)%h - (x+l)%h)) := by
  unfold teeth tooth
  rw [show x+r-l-1 = x-l-1+r by ring,show x+r+l = x+l+r by ring]
  ring

lemma teeth_short {p z l : ℤ} (hh : 1 < p/2) (hd : Duplicate p z l) (x : ℤ) :
    teeth (p/2) l (x+1) - teeth (p/2) l x = -4 ∨
    teeth (p/2) l (x+1) - teeth (p/2) l x = 2*(p/2)-4 := by
  have ha := remainder_step (by decide : (0:ℤ) < 1) hh (x-l-1)
  have hb := remainder_step (by decide : (0:ℤ) < 1) hh (x+l)
  have hc := residue_gap hd x
  have hp : 0 < p/2 := by omega
  have h₀ := Int.emod_lt_of_pos (x-l-1) hp
  have h₁ := Int.emod_lt_of_pos (x+l) hp
  have h₂ := Int.emod_nonneg (x-l-1+1) hp.ne'
  have h₃ := Int.emod_nonneg (x+l+1) hp.ne'
  rw [teeth_diff (p/2) 1]
  omega

lemma teeth_long {p z l r : ℤ} (hr : 0 < r) (hu : r < p/2) (hz : z-1 ≤ r)
    (hd : Duplicate p z l) (x : ℤ) :
    teeth (p/2) l (x+r) - teeth (p/2) l x = 2*(p/2)-4*r ∨
    teeth (p/2) l (x+r) - teeth (p/2) l x = 4*(p/2)-4*r := by
  have ha := remainder_step hr hu (x-l-1)
  have hb := remainder_step hr hu (x+l)
  have hc := residue_gap hd x
  have hp : 0 < p/2 := by omega
  have h₀ := Int.emod_nonneg (x-l-1) hp.ne'
  have h₁ := Int.emod_nonneg (x+l) hp.ne'
  have h₂ := Int.emod_lt_of_pos (x-l-1+r) hp
  have h₃ := Int.emod_lt_of_pos (x+l+r) hp
  rw [teeth_diff (p/2) r]
  omega

def fourWave (j : ℕ) (A : ℝ) (l x : ℤ) : ℝ := A*(teeth (P j/2) l x:ℝ)*rate j

/-- Ordinary slant increment and the smaller of the two conjugate increments. -/
def drift (j : ℕ) (A : ℝ) := -4*A*rate j
def low (j : ℕ) (A : ℝ) (r : ℤ) := A-4*A*(r:ℝ)*rate j

variable {j : ℕ} {l : ℤ}

lemma twice_half (j : ℕ) : 2*(P j/2) = P j := by
  obtain ⟨a,b,ha,-⟩ := period_form j
  unfold P
  omega

lemma fourWave_per (j : ℕ) (A : ℝ) (l : ℤ) : Cyclic (P j) (fourWave j A l) := by
  intro x y h
  have hd : 2*(P j/2) ∣ x-y := by rw [twice_half]; exact h
  unfold fourWave
  rw [teeth_period hd]

lemma fourWave_odd (hj : 3 ≤ j) (A : ℝ) (l x : ℤ) : fourWave j A l (-x) = -fourWave j A l x := by
  have hp := (geom_bounds hj).2.2
  unfold fourWave
  rw [teeth_odd (by omega),Int.cast_neg]
  ring

lemma fourWave_bound (hj : 3 ≤ j) {A : ℝ} (ha : 0 ≤ A) (hb : A ≤ 10) (l x : ℤ) :
    |fourWave j A l x| ≤ 10 := by
  have hp := (geom_bounds hj).2.2
  obtain ⟨h₁,h₂⟩ := teeth_size (h := P j/2) (by omega) l x
  rw [twice_half] at h₁ h₂
  have hv : |(teeth (P j/2) l x:ℝ)| ≤ (P j:ℝ) :=
    abs_le.mpr (by exact_mod_cast And.intro h₁ h₂)
  unfold fourWave
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_pos (rate_range hj).1]
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv ha)
    (rate_range hj).1.le)
  rw [mul_assoc,mul_rate hj,mul_one]
  exact hb

lemma fourWave_inc (j : ℕ) (A : ℝ) (l x r : ℤ) : inc (fourWave j A l) x r =
    A*((teeth (P j/2) l (x+r) - teeth (P j/2) l x:ℤ):ℝ)*rate j := by
  unfold inc fourWave
  rw [Int.cast_sub]
  ring

theorem fourWave_slant (hj : 3 ≤ j) (hd : Duplicate (P j) (X j) l) (A : ℝ) (x : ℤ) :
    inc (fourWave j A l) x 1 = drift j A ∨
    inc (fourWave j A l) x 1 = drift j A + A := by
  have hp := (geom_bounds hj).2.2
  rw [fourWave_inc]
  unfold drift
  rcases teeth_short (by omega) hd x with h|h
  · left; rw [h,Int.cast_neg,Int.cast_ofNat]; ring
  · right
    rw [h,twice_half,Int.cast_sub,Int.cast_ofNat]
    linarith [congrArg (fun x => A*x) (mul_rate hj)]

theorem fourWave_long (hj : 3 ≤ j) (hd : Duplicate (P j) (X j) l)
    (A : ℝ) (x : ℤ) {r : ℤ} (hr : r = Y j ∨ r = X j) :
    inc (fourWave j A l) x r = low j A r ∨
    inc (fourWave j A l) x r = low j A r + A := by
  have ht := transition_range hj
  have he := twice_half j
  have hy := diag_step j
  rw [fourWave_inc]
  unfold low
  rcases teeth_long (r := r) (by omega) (by omega) (by omega) hd x with h|h
  · left
    rw [h,twice_half,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    linarith [congrArg (fun x => A*x) (mul_rate hj)]
  · right
    have h₂ : 4*(P j/2) = 2*P j := by omega
    rw [h,h₂,Int.cast_sub,Int.cast_mul,Int.cast_mul,Int.cast_ofNat,Int.cast_ofNat]
    linarith [congrArg (fun x => A*x) (mul_rate hj)]

end Separation.Square.InfiniteJumps.Grid
