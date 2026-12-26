import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Arithmetic end of the overlapping-path argument. The geometric tree
construction and external-neighbor assignment are in the accompanying paper.
No assumption about directions, integrality of the side or stress rank
is used in this arithmetic implication. -/
noncomputable section
namespace Separation.Fourth.Tree
open Real

/-- v fixed tree sites, m outside sites, k common edges.
The two alternatives reflect whether some moving site is selected twice. -/
def estimate (L : ℝ) (v m k : ℕ) : Prop :=
  (k ≤ 2*m ∧ 2*L ≤ (v:ℝ)-1+(√2-1)*k) ∨
  (k ≤ 2*m+1 ∧ 2*L ≤ (v:ℝ)-1+(√2-1)*k-√2)

theorem length_bound {L : ℝ} {v m k : ℕ} (hm : 1 ≤ m)
    (h : estimate L v m k) : 2*L ≤ (v:ℝ)+m-4+2*√2 := by
  have hr : (1:ℝ) ≤ √2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have hr' : √2 ≤ 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have h0 := mul_nonneg (sub_nonneg.mpr hm') (show 0 ≤ 3-2*√2 by linarith)
  rcases h with ⟨hk,hs⟩|⟨hk,hs⟩
  · have hh := mul_le_mul_of_nonneg_left
      (show (k:ℝ) ≤ 2*m by exact_mod_cast hk) (sub_nonneg.mpr hr)
    linarith only [h0,hh,hs]
  have hh := mul_le_mul_of_nonneg_left
    (show (k:ℝ) ≤ 2*m+1 by exact_mod_cast hk) (sub_nonneg.mpr hr)
  linarith only [h0,hh,hs]

theorem spacing_bound {s : ℝ} {v m k n : ℕ} (hs : 0 < s)
    (hn : n = v + m) (hm : 1 ≤ m) (h : estimate s⁻¹ v m k) :
    2/((n:ℝ)-4+2*√2) ≤ s ∧ 2 < ((n:ℝ)-1)*s := by
  have h1 := length_bound hm h
  have h2 : 2/s ≤ (n:ℝ)-4+2*√2 := by rw [div_eq_mul_inv,hn,Nat.cast_add]; exact h1
  have h3 : 0 < (n:ℝ)-4+2*√2 := lt_of_lt_of_le (by positivity) h2
  have hr : √2 < 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact ⟨(div_le_iff₀ h3).mpr (by rw [mul_comm]; exact (div_le_iff₀ hs).mp h2),
    (div_lt_iff₀ hs).mp (lt_of_le_of_lt h2 (by linarith))⟩

end Separation.Fourth.Tree
