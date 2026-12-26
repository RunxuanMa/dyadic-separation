import Separation.JumpOddFamily
import Separation.JumpGrid

/-! # Isolation and strict suboptimality for every sufficiently large odd grid -/
noncomputable section
namespace Separation.Square.JumpOdd
open Geometry Distance Filter Topology
variable {m : ℕ}

theorem score_gap (hm : 500000000000 ≤ m) :
    score (allPairs (Site m)) grid + (Fintype.card (Site m) : ℝ)^2 / 100000000000 ≤
      score (allPairs (Site m)) alt :=
  transfer hm (JumpGrid.score_gap_twice (by omega))

/-- Odd counterpart to JumpGrid.grid_example. The gap below counts unordered pairs. -/
theorem grid_example (hm : 500000000000 ≤ m) :
    0 < 1 / length m ∧
    grid (m := m) ∈ levelAt N B (1/length m) ∧
    (∀ᶠ y in 𝓝 (grid (m := m)), y ∈ levelAt N B (1/length m) → y = grid) ∧
    grid (m := m) ∉ Trace N B ((1/length m)^2) ∧
    (∃ t : ℝ, 1/length m < t ∧ alt (m := m) ∈ levelAt N B t) ∧
    score (allPairs (Site m)) grid / 2 + (Fintype.card (Site m) : ℝ)^2 / 200000000000 ≤
    score (allPairs (Site m)) alt / 2 := by
  have hm' : 1 ≤ m := by omega
  refine ⟨one_div_pos.mpr (len_pos hm'),grid_ok hm',(grid_isolated hm').1,
    (grid_isolated hm').2,alt_ok (by omega),?_⟩
  linarith only [score_gap hm]

/-- For every side count at least 10¹², the full square mesh is isolated
at an interior spacing and its deficit in the unordered distance sum is
at least the number of sites squared divided by 200 billion. -/
theorem every_large_grid {k : ℕ} (hk : 1000000000000 ≤ k) : HasWitness k := by
  obtain ⟨r,hr,he|ho⟩ : ∃ r : ℕ, 500000000000 ≤ r ∧ (k = 2*r ∨ k = 2*r+1) :=
    ⟨k/2,by omega,by omega⟩
  · subst k
    refine ⟨JumpGrid.Site r,inferInstance,JumpGrid.grid,JumpGrid.alt,
      JumpGrid.card_site r,even_covers r,?_⟩
    rw [show ((2*r:ℕ):ℝ)-1 = JumpGrid.length r by simp [JumpGrid.length]]
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := JumpGrid.grid_example (by omega : 100000000000 ≤ r)
    exact ⟨h₀,h₁,h₂,h₃,h₄,by linarith only [h₅,sq_nonneg (Fintype.card (JumpGrid.Site r) : ℝ)]⟩
  subst k
  refine ⟨Site r,inferInstance,grid,alt,card_site r,odd_covers r,?_⟩
  rw [show ((2*r+1:ℕ):ℝ)-1 = length r by simp [length]]
  exact grid_example hr

end Separation.Square.JumpOdd
