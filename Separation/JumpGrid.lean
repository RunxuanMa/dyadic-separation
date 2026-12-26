import Separation.JumpGridOrbit

/-! # An infinite family of disappearing, strictly suboptimal square grids -/
noncomputable section
namespace Separation.Square.JumpGrid
open Geometry Distance Finset Filter Topology

variable {m : ℕ}

private lemma distance_swap (x y : Site m → Plane) :
    (∑ i, ∑ j, ‖x j-y i‖) = ∑ i, ∑ j, ‖y j-x i‖ := by
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => norm_sub_rev _ _

private lemma distance_self (x : Site m → Plane) :
    (∑ i, ∑ j, ‖x j-x i‖) = score (allPairs (Site m)) x := by
  rw [sum_comm,score_all]

private lemma compare (hm : 100000000000 ≤ m) (x : Site m → Plane)
    (hx : ∀ p, Inside (x p)) :
    (∑ i, ∑ j : Site m, ‖grid j-x i‖) + (Fintype.card (Site m) : ℝ)^2 / 100000000000 ≤
    ∑ i, ∑ j : Site m, ‖alt j-x i‖ := by
  have h := sum_le_sum (s := univ) (fun i _ => potential_gain hm (hx i))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,← pow_two] at h
  exact h

/-- Both endpoints of every ordered pair can be replaced. -/
theorem score_gap_twice (hm : 100000000000 ≤ m) :
    score (allPairs (Site m)) grid + (Fintype.card (Site m) : ℝ)^2 / 50000000000 ≤
    score (allPairs (Site m)) alt := by
  obtain ⟨_,_,ha⟩ := alt_ok (m := m) (by omega)
  have h1 := compare hm grid (fun i => inside_iff.mpr ((grid_ok (m := m) (by omega)).2 i))
  have h2 := compare hm alt (fun i => inside_iff.mpr (ha.2 i))
  rw [distance_self,distance_swap] at h1
  rw [distance_self] at h2
  linarith only [h1,h2]

theorem score_gap (hm : 100000000000 ≤ m) :
    score (allPairs (Site m)) grid + (Fintype.card (Site m) : ℝ)^2 / 100000000000 ≤
    score (allPairs (Site m)) alt := by
  linarith only [score_gap_twice hm,sq_nonneg (Fintype.card (Site m) : ℝ)]

theorem card_site (m : ℕ) : Fintype.card (Site m) = (2*m)^2 := by
  simp only [Site,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  ring

/-- For every sufficiently large even side count, the mesh is an interior
spacing. The isolated grid disappears there, with a strictly better competitor
already feasible to its right. The final bound counts unordered pairs. -/
theorem grid_example (hm : 100000000000 ≤ m) :
    0 < 1 / length m ∧
    grid (m := m) ∈ levelAt N B (1/length m) ∧
    (∀ᶠ y in 𝓝 (grid (m := m)), y ∈ levelAt N B (1/length m) → y = grid) ∧
    grid (m := m) ∉ Trace N B ((1/length m)^2) ∧
    (∃ t : ℝ, 1/length m < t ∧ alt (m := m) ∈ levelAt N B t) ∧
    score (allPairs (Site m)) grid / 2 + (Fintype.card (Site m) : ℝ)^2 / 100000000000 ≤
    score (allPairs (Site m)) alt / 2 := by
  have hm' : 1 ≤ m := by omega
  refine ⟨one_div_pos.mpr (len_pos hm'),grid_ok hm',(grid_isolated hm').1,
    (grid_isolated hm').2,alt_ok (by omega),?_⟩
  linarith only [score_gap_twice hm]

end Separation.Square.JumpGrid
