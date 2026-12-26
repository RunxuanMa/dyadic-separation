import Separation.JumpBall

/-! # Surplus sites away from an arbitrary center -/
noncomputable section
namespace Separation.Square.Jump
open Finset
open scoped Classical

theorem far_capacity {n : ℕ} {P D : Finset Plane} {t r : ℝ} (ht : 0 < t)
    (hs : 1/100 ≤ t*Real.sqrt n) (hr : 0 < r) (ht' : t ≤ r/10^4) (hp : Pack t P)
    (hD : D ⊆ P) (hcard : D.card+n=P.card) (hcap : (1+r^2)*(n:ℝ) ≤ P.card)
    (z : Plane) : r^2/10^45*n ≤ ((D.filter (fun p => r/10^4 ≤ ‖p-z‖)).card:ℝ) := by
  let S := P.filter (fun p => ‖p-z‖ ≤ r/10^4)
  let T := D.filter (fun p => r/10^4 ≤ ‖p-z‖)
  have hu : D ⊆ S ∪ T := by
    intro p h
    rcases le_total ‖p-z‖ (r/10^4) with he|he
    · exact mem_union_left _ (mem_filter.mpr ⟨hD h,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨h,he⟩)
  have hc : (D.card : ℝ) ≤ (S.card:ℝ) + T.card := by
    exact_mod_cast (card_le_card hu).trans (card_union_le S T)
  have h : 4*(r/10^4)/t+1 ≤ r*Real.sqrt n/2 := by
    rw [← le_sub_iff_add_le,div_le_iff₀ ht]
    linarith [mul_le_mul_of_nonneg_left hs hr.le]
  have hb : (S.card:ℝ) ≤ r^2*n/4 := by
    refine (ball_capacity (by positivity : 0 ≤ r/10^4) ht hp z).trans
      ((pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_)
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hd : (D.card:ℝ)+n=P.card := by exact_mod_cast hcard
  change _ ≤ (T.card:ℝ)
  linarith only [hd,hc,hb,hcap,mul_nonneg (sq_nonneg r) (Nat.cast_nonneg (α := ℝ) n)]

end Separation.Square.Jump
