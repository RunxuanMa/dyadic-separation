import Phase
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The choice lemma, in a finite form stable under the error in (10).
The proof uses only a one-sided bound 8q + error ≤ 2.202.
No control on the size of the first difference is required.
-/

noncomputable section
namespace Separation.Square.InfiniteJumps

def second (P : ℤ → ℝ) (j : ℤ) : ℝ := P (j+1) + P (j-1) - 2*P j

/-- The index of P counts horizontal steps from m, not slant steps. -/
def Curvature (p z m : ℤ) (c : ℝ) (P : ℤ → ℝ) : Prop :=
  ∀ j : ℤ, -18 ≤ j → j ≤ 0 → ∀ d : ℤ, Label p z (m+j*z) d →
    second P j ≤ (2202/1000 - (d:ℝ))*c

variable {p z m : ℤ} {c : ℝ} {P : ℤ → ℝ}

private theorem pair_bound (h : Strip p z m) (cuts : OffCuts p z m)
    (curv : Curvature p z m c P) :
    second P (-3) + second P (-5) ≤ (1404/1000)*c := by
  rcases lt_or_gt_of_ne cuts.2 with h₃|h₅
  · have a := curv (-3) (by decide) (by decide) 2 (label_3 h h₃)
    have b := curv (-5) (by decide) (by decide) 1 (label_baseline ..)
    norm_num at a b
    linarith
  · have a := curv (-3) (by decide) (by decide) 1 (label_baseline ..)
    have b := curv (-5) (by decide) (by decide) 2 (label_5 h h₅)
    norm_num at a b
    linarith

set_option maxHeartbeats 2200000 in
private theorem backwards (h : Strip p z m) (cuts : OffCuts p z m)
    (hc : 0 < c) (curv : Curvature p z m c P) (hs : -(c/50) < P 1 - P 0) :
    c/50 ≤ P 0 + P 1 - 2*P (-18) ∧ c/50 ≤ P 0 + P 1 - 2*P (-19) := by
  have h35 := pair_bound h cuts curv
  have h0 := curv 0 (by decide) (by decide) 3 (label_0 h)
  have h1 := curv (-1) (by decide) (by decide) 1 (label_baseline ..)
  have h2 := curv (-2) (by decide) (by decide) 3 (label_2 h)
  have h3 := curv (-3) (by decide) (by decide) 1 (label_baseline ..)
  have h4 := curv (-4) (by decide) (by decide) 3 (label_4 h)
  have h6 := curv (-6) (by decide) (by decide) 3 (label_6 h)
  have h7 := curv (-7) (by decide) (by decide) 1 (label_baseline ..)
  have h8 := curv (-8) (by decide) (by decide) 3 (label_8 h)
  have h9 := curv (-9) (by decide) (by decide) 3 (label_9 h)
  have h10 := curv (-10) (by decide) (by decide) 1 (label_baseline ..)
  have h11 := curv (-11) (by decide) (by decide) 3 (label_11 h)
  have h12 := curv (-12) (by decide) (by decide) 1 (label_baseline ..)
  have h13 := curv (-13) (by decide) (by decide) 3 (label_13 h)
  have h14 := curv (-14) (by decide) (by decide) 2 (label_14 h)
  have h15 := curv (-15) (by decide) (by decide) 3 (label_15 h)
  have h16 := curv (-16) (by decide) (by decide) 1 (label_baseline ..)
  have h17 := curv (-17) (by decide) (by decide) 3 (label_17 h)
  have h18 := curv (-18) (by decide) (by decide) 1 (label_baseline ..)
  norm_num [second] at h35 h0 h1 h2 h3 h4 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18
  constructor
  · linarith only [hc,hs,h35,h0,h1,h2,h3,h4,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17]
  · linarith only [hc,hs,h35,h0,h1,h2,h3,h4,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18]

/-- At least one duplicate beats the mean of the two neighboring weights.
Both the score loss and the lift of the selected phase are explicit. -/
theorem choose_shift (h : Strip p z m) (cuts : OffCuts p z m)
    (hc : 0 < c) (curv : Curvature p z m c P) :
    ∃ j : ℤ, (j = 1 ∨ j = -18 ∨ j = -19) ∧ Duplicate p z (m+j*z) ∧
      c/50 ≤ P 0 + P 1 - 2*P j := by
  rcases le_or_gt (P 1 - P 0) (-(c/50)) with hs|hs
  · exact ⟨1, .inl rfl, duplicate_next h, by linarith⟩
  obtain ⟨a,b⟩ := backwards h cuts hc curv hs
  rcases cuts.1 with hl|hr
  · exact ⟨-18, .inr (.inl rfl), duplicate_18 h hl, a⟩
  · exact ⟨-19, .inr (.inr rfl), duplicate_19 h hr, b⟩

end Separation.Square.InfiniteJumps
