import Depth

/-! A discrete discrepancy identity from the unscaled sawtooth. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {w g : ℤ → ℝ}

def phaseTV (j : ℕ) (g : ℤ → ℝ) :=
  ∑ i ∈ residues (P j), |g (i+1)-g i|

def phaseMass (j : ℕ) (w : ℤ → ℝ) := ∑ m ∈ residues (P j), w m

def phaseDrift (j : ℕ) (w : ℤ → ℝ) (r : ℤ) :=
  ∑ m ∈ residues (P j), |w (m+r) - w m|

def rawRamp (j : ℕ) (t : ℤ) : ℝ := (t%P j:ℤ)

def probe (j : ℕ) (w : ℤ → ℝ) (t : ℤ) :=
  ∑ m ∈ residues (P j), w m * rawRamp j (t-Y j*m)

lemma rawRamp_cyclic (j : ℕ) : Cyclic (P j) (rawRamp j) := by
  intro i l hi
  rw [rawRamp,rawRamp,Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hi)]

lemma rawRamp_bound (j : ℕ) (i : ℤ) : |rawRamp j i| ≤ P j := by
  unfold rawRamp; rw [← Int.cast_abs,abs_of_nonneg (Int.emod_nonneg _ (p_pos j).ne')]
  exact_mod_cast (Int.emod_lt_of_pos i (p_pos j)).le

lemma rawRamp_increment (hj : 3 ≤ j) (i : ℤ) :
    rawRamp j (i-1)-rawRamp j i = (if P j ∣ i then (P j:ℝ) else 0)-1 := by
  have hh : 1 < P j := by have := geom_bounds hj; omega
  have h := remainder_step (by decide : (0:ℤ)<1) hh (i-1)
  rw [sub_add_cancel] at h
  have h₁ := Int.emod_nonneg (i-1) (p_pos j).ne'
  have h₂ := Int.emod_lt_of_pos (i-1) (p_pos j)
  have h₃ := Int.emod_nonneg i (p_pos j).ne'
  unfold rawRamp
  split
  next he =>
    rw [Int.dvd_iff_emod_eq_zero] at he
    exact_mod_cast (show (i-1)%P j-i%P j = P j-1 by omega)
  next he =>
    rw [Int.dvd_iff_emod_eq_zero] at he
    exact_mod_cast (show (i-1)%P j-i%P j = 0-1 by omega)

lemma single_probe (hj : 3 ≤ j) (hg : Cyclic (P j) g) (z : ℤ) :
    ∑ i ∈ residues (P j), (g (i+1)-g i)*rawRamp j (i-z) =
    (P j:ℝ)*g z - phaseMass j g := by
  have h : Cyclic (P j) (fun i => rawRamp j (i-z)) := by
    intro i l hi; exact rawRamp_cyclic j _ _ (by rwa [sub_sub_sub_cancel_right])
  rw [summation_parts (p_pos j) hg h,← sum_residue (p_pos j) hg z,mul_sum,phaseMass,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [show i-1-z=i-z-1 by ring,rawRamp_increment hj]
  have he : P j ∣ i-z ↔ P j ∣ z-i := by rw [← neg_sub i z,dvd_neg]
  simp only [he]; split <;> ring

lemma probe_identity (hj : 3 ≤ j) (hg : Cyclic (P j) g) (w : ℤ → ℝ) :
    ∑ i ∈ residues (P j), (g (i+1)-g i)*(probe j w i - probe j w 0) =
    (P j:ℝ)*(∑ m ∈ residues (P j), w m*g (Y j*m)) - phaseMass j w * phaseMass j g := by
  rw [show ∑ i ∈ residues (P j), (g (i+1)-g i)*(probe j w i - probe j w 0) =
    ∑ i ∈ residues (P j), (g (i+1)-g i)*probe j w i by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,sum_shift (p_pos j) hg 1,sub_self,
        zero_mul,sub_zero]]
  unfold probe
  simp only [mul_sum]
  conv_lhs => rw [sum_comm]
  rw [show phaseMass j w = ∑ i ∈ residues (P j), w i by rfl,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_left_comm (P j:ℝ) (w m),← mul_sub,← single_probe hj hg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma probe_cyclic (j : ℕ) (w : ℤ → ℝ) : Cyclic (P j) (probe j w) := by
  intro t s h
  unfold probe
  refine sum_congr rfl fun i _ => ?_
  rw [rawRamp_cyclic j _ _ (by rwa [sub_sub_sub_cancel_right] : P j ∣ t-Y j*i-(s-Y j*i))]

lemma rawRamp_le (j : ℕ) (i : ℤ) {u : ℤ} (hu : 0 ≤ u) :
    rawRamp j (i+u) - rawRamp j i ≤ u := by
  have h := Int.emod_add_mul_ediv (i%P j+u) (P j)
  have hl := Int.emod_nonneg i (p_pos j).ne'
  have hn := mul_nonneg (p_pos j).le
    (Int.ediv_nonneg (show 0 ≤ i%P j+u by omega) (p_pos j).le)
  have he : (i+u)%P j = (i%P j+u)%P j := by
    rw [show i+u = i%P j+u+P j*(i/P j) by linarith [Int.emod_add_mul_ediv i (P j)],
      Int.add_mul_emod_self_left]
  unfold rawRamp; exact_mod_cast (show (i+u)%P j-i%P j ≤ u by omega)

lemma probe_le (hw : ∀ i, 0 ≤ w i) (j : ℕ) (t : ℤ) {u : ℤ} (hu : 0 ≤ u) :
    probe j w (t+u) - probe j w t ≤ phaseMass j w * u := by
  rw [probe,probe,← sum_sub_distrib,phaseMass,sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub,show t+u-Y j*i=t-Y j*i+u by ring]
  exact mul_le_mul_of_nonneg_left (rawRamp_le j _ hu) (hw _)

lemma probe_translate (hp : Cyclic (P j) w) {r s : ℤ} (hs : P j ∣ s-Y j*r) (t : ℤ) :
    |probe j w (t+s) - probe j w t| ≤ phaseDrift j w r * P j := by
  have hg : Cyclic (P j) (fun m => w m * rawRamp j (t+s-Y j*m)) := by
    intro x y h
    dsimp; rw [hp _ _ h]
    have he : P j ∣ t+s-Y j*x-(t+s-Y j*y) := by
      rw [show t+s-Y j*x-(t+s-Y j*y) = -(Y j)*(x-y) by ring]
      exact dvd_mul_of_dvd_right h _
    rw [rawRamp_cyclic j _ _ he]
  rw [probe,← sum_shift (p_pos j) hg r,probe,← sum_sub_distrib,phaseDrift,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun m _ => ?_
  have he : P j ∣ t+s-Y j*(m+r)-(t-Y j*m) := by
    rwa [show t+s-Y j*(m+r)-(t-Y j*m) = s-Y j*r by ring]
  rw [rawRamp_cyclic j _ _ he,← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (rawRamp_bound j _) (abs_nonneg _)

end Separation.Square.InfiniteJumps.Grid
