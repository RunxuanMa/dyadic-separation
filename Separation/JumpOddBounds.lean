import Separation.JumpOddRigid

/-! # Robustness of the ordered score gap under restriction -/
noncomputable section
namespace Separation.Square.JumpOdd
variable {m : ℕ}

private lemma count_bound (x : ℝ) (hx : 500000000000 ≤ x) :
    2 * ((2*(x+1))^4 - (2*x+1)^4) + (2*x+1)^4 / x +
      (2*x+1)^4 / 100000000000 ≤ (2*(x+1))^4 / 50000000000 := by
  have hp : 0 < x := by linarith
  have hv : (2*x+1)^4 ≤ (2*(x+1))^4 := by
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have hg : x * ((2*(x+1))^4 - (2*x+1)^4) ≤ 2 * (2*(x+1))^4 := by
    linarith only [hp,sq_nonneg x,pow_nonneg hp.le 3]
  have hc := mul_le_mul_of_nonneg_right hx (pow_nonneg (by positivity : 0 ≤ 2*(x+1)) 4)
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_add,mul_div_cancel₀ _ hp.ne']
  linarith only [hg,hv,hc,mul_le_mul_of_nonneg_left hv hp.le]

lemma card_bound (hm : 500000000000 ≤ m) :
    2 * ((Fintype.card (JumpGrid.Site (m+1)) : ℝ)^2 - (Fintype.card (Site m) : ℝ)^2) +
      (Fintype.card (Site m) : ℝ)^2 / m + (Fintype.card (Site m) : ℝ)^2 / 100000000000 ≤
      (Fintype.card (JumpGrid.Site (m+1)) : ℝ)^2 / 50000000000 := by
  have h := count_bound m (by exact_mod_cast hm)
  simp only [JumpGrid.Site,Site,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  push_cast
  convert h using 1 <;> ring

end Separation.Square.JumpOdd
