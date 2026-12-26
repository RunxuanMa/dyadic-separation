import Variation

/-! Mean and phase variation of a row of the reflected rectangle. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ}

lemma wave_abs (hj : 3 ≤ j) (u : ℤ) : |wave j u| ≤ 1 := by
  have hp := (geom_bounds hj).2.2
  have hz : 0 < P j/2 := by omega
  have he : -P j ≤ tooth (P j/2) (u-1) ∧ tooth (P j/2) (u-1) ≤ P j := by
    have := Int.emod_nonneg (u-1) hz.ne'
    have := Int.emod_lt_of_pos (u-1) hz
    unfold tooth; omega
  have ht : |(tooth (P j/2) (u-1):ℝ)| ≤ P j := by rw [abs_le]; exact_mod_cast he
  unfold wave
  rw [abs_mul,abs_neg,abs_of_pos (rate_range hj).1]
  exact (mul_le_mul_of_nonneg_right ht (rate_range hj).1.le).trans_eq (mul_rate hj)

lemma wave_inc (hj : 3 ≤ j) (u : ℤ) {r : ℤ} (hr : 0 ≤ r) (hu : r < P j/2) :
    wave j (u+r) - wave j u ≤ 2*(r:ℝ)*rate j := by
  rcases hr.eq_or_lt with h|h
  · rw [← h]; simp
  have he : tooth (P j/2) (u-1) - tooth (P j/2) (u+r-1) ≤ 2*r := by
    have := remainder_step h hu (u-1)
    unfold tooth
    rw [show u+r-1 = u-1+r by ring]; omega
  have he' : (tooth (P j/2) (u-1):ℝ) - tooth (P j/2) (u+r-1) ≤ 2*(r:ℝ) := by
    exact_mod_cast he
  unfold wave
  linarith [mul_le_mul_of_nonneg_right he' (rate_range hj).1.le]

lemma wave_reflect (hj : 3 ≤ j) (u : ℤ) : wave j (1-u) = -wave j u := by
  have hp := (geom_bounds hj).2.2
  unfold wave
  rw [show 1-u-1 = -1-(u-1) by ring,tooth_odd (by omega),Int.cast_neg]
  ring

lemma cycle_zero (hj : 3 ≤ j) (c : ℤ) :
    ∑ t ∈ Icc 0 (P j/2-1), wave j (c+t) = 0 := by
  let n := P j/2
  have hp := (geom_bounds hj).2.2
  have hn : 0 < n := by unfold n; omega
  let f (i : ℤ) := (1-2*c-i)%n
  have hf (i : ℤ) : f i ∈ Icc 0 (n-1) :=
    mem_Icc.mpr ⟨Int.emod_nonneg _ hn.ne',by
      have := Int.emod_lt_of_pos (1-2*c-i) hn
      unfold f; omega⟩
  have hi (i : ℤ) (h : i ∈ Icc 0 (n-1)) : f (f i) = i := by
    rw [mem_Icc] at h
    have ht := Int.emod_add_mul_ediv (1-2*c-i) n
    unfold f
    rw [show 1-2*c-(1-2*c-i)%n = i+n*((1-2*c-i)/n) by linarith,
      Int.add_mul_emod_self_left,Int.emod_eq_of_lt h.1 (by omega)]
  have hs : ∑ t ∈ Icc 0 (n-1), wave j (c+t) =
      ∑ t ∈ Icc 0 (n-1), -wave j (c+t) := by
    refine sum_bij' (fun i _ => f i) (fun i _ => f i) (fun i _ => hf i)
      (fun i _ => hf i) hi hi ?_
    intro i _
    change wave j (c+i) = -wave j (c+f i)
    have he : c+f i = 1-(c+i)+P j/2*(-((1-2*c-i)/n)) := by
      change c+(1-2*c-i)%n = 1-(c+i)+n*(-((1-2*c-i)/n))
      linarith [Int.emod_add_mul_ediv (1-2*c-i) n]
    rw [he,wave_period,wave_reflect hj,neg_neg]
  rw [sum_neg_distrib] at hs
  change ∑ t ∈ Icc 0 (n-1), wave j (c+t) = 0
  linarith

def rowSum (j : ℕ) (n a : ℤ) (f : ℤ → ℝ) (t : ℤ) :=
  ∑ i ∈ Icc 0 n, f i * wave j (a*i+t)

lemma row_period (j : ℕ) (n a : ℤ) (f : ℤ → ℝ) (t q : ℤ) :
    rowSum j n a f (t+P j/2*q) = rowSum j n a f t := by
  simp only [rowSum,← add_assoc,wave_period]

lemma row_zero (hj : 3 ≤ j) (n a : ℤ) (f : ℤ → ℝ) :
    ∑ t ∈ Icc 0 (P j/2-1), rowSum j n a f t = 0 := by
  unfold rowSum
  rw [sum_comm]
  simp only [← mul_sum,cycle_zero hj,mul_zero,sum_const_zero]

def PositiveRow (n : ℤ) (f : ℤ → ℝ) := (∀ i, 0 ≤ f i ∧ f i ≤ 4) ∧
  ∑ i ∈ Icc 0 n, |f i - f (i-2)| ≤ 12

variable {n a : ℤ} {f : ℤ → ℝ}

lemma row_inc (hj : 3 ≤ j) (hn : 0 ≤ n) (hf : PositiveRow n f) (a t : ℤ)
    {r : ℤ} (hr : 0 ≤ r) (hu : r < P j/2) :
    rowSum j n a f (t+r) - rowSum j n a f t ≤ ((n:ℝ)+1) * (8*r*rate j) := by
  unfold rowSum
  rw [← sum_sub_distrib,← card_line hn,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sub, ← add_assoc]
  have hh : 0 ≤ 2 * (r:ℝ) * rate j :=
    mul_nonneg (by positivity) (rate_range hj).1.le
  apply (mul_le_mul_of_nonneg_left (wave_inc hj _ hr hu) (hf.1 i).1).trans
  linarith [mul_le_mul_of_nonneg_right (hf.1 i).2 hh]

lemma row_translate (hj : 3 ≤ j) (hn : 0 ≤ n) (hf : PositiveRow n f) (a t : ℤ) :
    |rowSum j n a f (t+2*a) - rowSum j n a f t| ≤ 28 := by
  let g (i : ℤ) := f i * wave j (a*i+(t+2*a))
  have hg (i : ℤ) : |g i| ≤ 4 := by
    unfold g
    rw [abs_mul,abs_of_nonneg (hf.1 i).1]
    exact (mul_le_of_le_one_right (hf.1 i).1 (wave_abs hj _)).trans (hf.1 i).2
  have h₁ : |(∑ i ∈ Icc 0 n, g (i-2)) - rowSum j n a f t| ≤ 12 := by
    rw [rowSum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    refine le_trans (sum_le_sum ?_) hf.2
    intro i _
    unfold g
    rw [show a*(i-2)+(t+2*a) = a*i+t by ring, ← sub_mul,abs_mul,
      abs_sub_comm (f (i-2))]
    exact mul_le_of_le_one_right (abs_nonneg _) (wave_abs hj _)
  rw [show rowSum j n a f (t+2*a) = ∑ i ∈ Icc 0 n, g (i-2) - border n g by
    rw [← translate_two hn]; unfold g rowSum; ring]
  have h₂ := border_bound n g 4 (fun i _ => hg i)
  simp only [abs_le] at *
  constructor <;> linarith

lemma iterate_shift (F : ℤ → ℝ) (s : ℤ) (c : ℝ)
    (h : ∀ t, |F (t+s)-F t| ≤ c) (t q : ℤ) : |F (t+q*s)-F t| ≤ |(q:ℝ)| * c := by
  have aux (u : ℤ) (d : ℕ) : |F (u+d*s)-F u| ≤ (d:ℝ)*c := by
    induction d with
    | zero => simp
    | succ d ih =>
      push_cast
      rw [show u+((d:ℤ)+1)*s = u+d*s+s by ring]
      have ha := h (u+d*s)
      simp only [abs_le] at *
      constructor <;> linarith
  rcases le_total 0 q with hq|hq
  · have he := aux t q.toNat
    rw [Int.toNat_of_nonneg hq,← Int.cast_natCast,Int.toNat_of_nonneg hq] at he
    rw [abs_of_nonneg (by exact_mod_cast hq : 0 ≤ (q:ℝ))]
    exact he
  have he := aux (t+q*s) (-q).toNat
  rw [Int.toNat_of_nonneg (by omega),← Int.cast_natCast,Int.toNat_of_nonneg (by omega),
    Int.cast_neg,show t+q*s +-q*s = t by ring,abs_sub_comm] at he
  rw [abs_of_nonpos (by exact_mod_cast hq : (q:ℝ) ≤ 0)]
  exact he

end Separation.Square.InfiniteJumps.Grid
