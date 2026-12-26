import CoreLink

/-! The linear part of the slant penalty after clipping and selecting low windows. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {E M : ℝ} {v : ℤ → ℝ}

def factor (p : Params j) := theta p*p.A

def linearLoss (p : Params j) (s : Stairs j) (v : ℤ → ℝ) (i : ℤ) :=
  factor p * (2*lowDiff s v (Y j) i - inc v i (Y j))

def gapLoss (p : Params j) (f : ℤ → ℝ) (s : Stairs j) (v : ℤ → ℝ) (i : ℤ) :=
  deficit (losses p f i - linearLoss p s v i)

lemma factor_range (hj : 3 ≤ j) (p : Params j) :
    49 ≤ factor p ∧ factor p ≤ 60 := by
  unfold factor; constructor <;> nlinarith [theta_range hj p,p.amp]

lemma linear_piece (p : Params j) (s : Stairs j) (v : ℤ → ℝ) (i : ℤ) :
    linearLoss p s v i =
      if s.q (i+Y j) ≤ s.q i+1 then factor p * inc v i (Y j)
      else -(factor p * inc v i (Y j)) := by
  unfold linearLoss lowDiff; split <;> ring

lemma linear_per (p : Params j) (s : Stairs j) (hp : Cyclic (P j) v) :
    Cyclic (P j) (linearLoss p s v) := by
  intro i l hi
  unfold linearLoss inc
  rw [lowDiff_per s hp _ _ _ hi,hp _ _ hi,hp (i+Y j) (l+Y j) (by rwa [add_sub_add_right_eq_sub])]

lemma gap_per (p : Params j) (s : Stairs j) (hf : Cyclic (P j) f) (hp : Cyclic (P j) v) :
    Cyclic (P j) (gapLoss p f s v) := by
  intro i l hi
  unfold gapLoss
  rw [hf.losses p _ _ hi,linear_per p s hp _ _ hi]

lemma linear_total (p : Params j) (s : Stairs j) (hp : Cyclic (P j) v) :
    phaseMass j (linearLoss p s v) =
      2*factor p*(phaseMass j (upLow s v)-phaseMass j (lowNeg s v (Y j))) := by
  have he (i : ℤ) : lowDiff s v (Y j) i = upLow s v i - lowNeg s v (Y j) i := by
    unfold upLow lowNeg deficit
    simp only [max_def]; split_ifs <;> linarith
  simp only [phaseMass,linearLoss,inc,he,sum_sub_distrib,← mul_sum,sum_shift (p_pos j) hp]; ring

lemma Limited.linear_cap (hv : Limited j v M) (hj : 3 ≤ j) (p : Params j) (s : Stairs j) (i : ℤ) :
    |linearLoss p s v i| ≤ 120*M := by
  have hf : |factor p| ≤ 60 := by rw [abs_le]; constructor <;> linarith [factor_range hj p]
  rw [linear_piece]
  have hh := mul_le_mul hf (hv.cap (Y j) i) (abs_nonneg _) (by norm_num)
  split <;> simp only [abs_neg,abs_mul] <;> linarith

lemma Limited.linear_tv (hv : Limited j v M) (hj : 3 ≤ j) (p : Params j) (s : Stairs j) :
    phaseTV j (linearLoss p s v) ≤ 13000*M := by
  let r (i : ℤ) := levelVar s v M i
  have he (i : ℤ) : |linearLoss p s v (i+1)-linearLoss p s v i| ≤
      180*(r i+r (i+Y j)) := by
    rw [linearLoss,linearLoss,← mul_sub,abs_mul]
    have hf : |factor p| ≤ 60 := by rw [abs_le]; constructor <;> linarith [factor_range hj p]
    apply (mul_le_mul_of_nonneg_right hf (abs_nonneg _)).trans
    unfold inc r
    rw [show i+1+Y j=i+Y j+1 by ring]
    have ht := abs_le.mp (hv.ld_step s (Y j) i)
    have hh := abs_le.mp (hv.step s i)
    have hu := abs_le.mp (hv.step s (i+Y j))
    rw [← abs_of_pos (show (0:ℝ)<60 by norm_num),← abs_mul,abs_le]
    constructor <;> linarith
  apply (sum_le_sum (s := residues (P j)) (fun i _ => he i)).trans
  unfold r
  rw [← mul_sum,sum_add_distrib,sum_shift (p_pos j) (levelVar_per s hv.1 M)]
  have hh := hv.levelVar_sum s
  unfold phaseMass at hh
  linarith [hv.nonneg]

end Separation.Square.InfiniteJumps.Grid
