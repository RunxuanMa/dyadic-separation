import Separation.JumpOddTrim
import Separation.JumpOddBounds

/-! # A strictly separated odd-grid competitor by restricting the next even one -/
noncomputable section
namespace Separation.Square.JumpOdd
open Geometry Distance

variable {m : ℕ}

theorem card_site (m : ℕ) : Fintype.card (Site m) = (2*m+1)^2 := by
  simp only [Site,Fintype.card_prod,Fintype.card_fin,pow_two]

theorem alt_ok (hm : 501 ≤ m) :
    ∃ t : ℝ, 1 / length m < t ∧ alt (m := m) ∈ levelAt N B t := by
  have hp := len_pos (by omega : 1 ≤ m)
  have he := JumpGrid.len_pos (by omega : 1 ≤ m+1)
  have hs := JumpGrid.alt_margin (by omega : 100 ≤ m+1)
  refine ⟨(1001/1000)/JumpGrid.length (m+1), ?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ hp he]
    have hm' : (501:ℝ) ≤ m := by exact_mod_cast hm
    unfold length JumpGrid.length
    push_cast
    linarith
  · exact fun p q h => hs.1 (embed p) (embed q) (embed_injective.ne h)
  exact fun p => hs.2 (embed p)

/-- An ordered gap for the even grid controls the gap after deleting
one row and column and rescaling the regular grid. -/
theorem transfer (hm : 500000000000 ≤ m)
    (he : score (allPairs (JumpGrid.Site (m+1))) JumpGrid.grid +
      (Fintype.card (JumpGrid.Site (m+1)) : ℝ)^2 / 50000000000 ≤
      score (allPairs (JumpGrid.Site (m+1))) JumpGrid.alt) :
    score (allPairs (Site m)) grid + (Fintype.card (Site m) : ℝ)^2 / 100000000000 ≤
      score (allPairs (Site m)) alt := by
  have hi (p : JumpGrid.Site (m+1)) : Inside (JumpGrid.alt p) :=
    inside_iff.mpr ((JumpGrid.alt_margin (by omega : 100 ≤ m+1)).2 p)
  have ha := (trim_score embed embed_injective JumpGrid.alt hi).2
  change score (allPairs (Site m)) grid + (Fintype.card (Site m) : ℝ)^2 / 100000000000 ≤
    score (allPairs (Site m)) (JumpGrid.alt ∘ embed)
  linarith only [he,ha,grid_trim (by omega : 1 ≤ m),card_bound hm]

end Separation.Square.JumpOdd
