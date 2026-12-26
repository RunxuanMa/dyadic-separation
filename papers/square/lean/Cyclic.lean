import Cuts
import Mathlib.Tactic.GCongr
import Mathlib.Data.Fintype.EquivFin

/-! Reflected phase coordinates for a complete staggered grid. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

abbrev W (j : ℕ) : ℤ := M j
abbrev V (j : ℕ) : ℤ := k j
abbrev P (j : ℕ) : ℤ := period j
abbrev X (j : ℕ) : ℤ := Z j
abbrev Y (j : ℕ) : ℤ := T j

/-- An integer rectangle scaled to side M*k. Two columns per index in a row. -/
abbrev Site (j : ℕ) := Fin ((M j + 1) / 2) × Fin (k j + 1)
def row {j : ℕ} (a : Site j) : ℤ := a.2.val
def col {j : ℕ} (a : Site j) : ℤ := 2*(a.1.val:ℤ) + row a % 2

theorem card_site (j : ℕ) : Fintype.card (Site j) = population j := by
  simp only [Site, Fintype.card_prod, Fintype.card_fin]
  have he : 2 * ((M j+1)/2) = M j + 1 := by have := parity j; omega
  have h := congrArg (· * (k j + 1)) he
  dsimp at h
  rw [mul_assoc, ← population_exact] at h
  omega

def number (j : ℕ) : Fin (population j) ≃ Site j :=
  (Fintype.equivFinOfCardEq (card_site j)).symm

variable {j : ℕ}

theorem col_range (a : Site j) : 0 ≤ col a ∧ col a ≤ W j := by
  unfold col W
  have := a.1.isLt
  omega

theorem row_range (a : Site j) : 0 ≤ row a ∧ row a ≤ V j := by
  unfold row V
  have := a.2.isLt
  omega

theorem site_ext {a b : Site j} (hi : col a = col b) (hl : row a = row b) : a = b := by
  unfold col at hi
  unfold row at *
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem parity_site (a : Site j) : col a % 2 = row a % 2 := by unfold col; omega

theorem geom_bounds (hj : 3 ≤ j) :
    10000 ≤ W j ∧ 7000 ≤ V j ∧ 140000000 ≤ P j := by
  obtain ⟨hm,hk⟩ := large_coordinates hj
  unfold W V P period
  exact_mod_cast (show 10000 ≤ M j ∧ 7000 ≤ k j ∧ 140000000 ≤ 2*M j*k j from
    ⟨hm,hk,by nlinarith⟩)

theorem area (j : ℕ) : P j = 2 * W j * V j := by
  simp [P,period,W,V]

theorem hor_step (j : ℕ) : X j = 2 * (L j:ℤ) * V j := by
  simp [X,Z,V]

theorem diag_step (j : ℕ) : Y j + 1 = X j := by
  unfold X Y
  exact_mod_cast T_succ j

theorem involution (j : ℕ) : Y j ^ 2 = 1 + 2 * (L j:ℤ) * H j * P j := by
  unfold P Y
  exact_mod_cast T_square j

theorem transition (j : ℕ) : (L j:ℤ) * V j = H j * W j + 1 := by
  unfold V W
  exact_mod_cast (bezout j).1

def phase (j : ℕ) (i l : ℤ) := (L j:ℤ)*V j*i - (H j:ℤ)*W j*l

theorem forward (j : ℕ) (i l : ℤ) : phase j (i+1) (l+1) = phase j i l + 1 := by
  unfold phase
  linarith [transition j]

theorem backward (j : ℕ) (i l : ℤ) : phase j (i+1) (l-1) = phase j i l + Y j := by
  unfold phase
  linarith [transition j, diag_step j, hor_step j]

theorem horizontal (j : ℕ) (i l : ℤ) : phase j (i+2) l = phase j i l + X j := by
  unfold phase
  linarith [hor_step j]

/-- The two reflected phases are conjugate modulo the full period. -/
def Paired (j : ℕ) (m n : ℤ) : Prop := P j ∣ Y j * m - n

theorem paired_phase (j : ℕ) (i l : ℤ) :
    Paired j (phase j i l) (phase j i (-l)) := by
  refine ⟨(L j:ℤ)*H j*(i-l),?_⟩
  have h := transition j
  have he : Y j = 2 * ((L j:ℤ)*V j) - 1 := by linarith [diag_step j,hor_step j]
  rw [he, area]
  unfold phase
  have h₁ := congrArg (fun x => 2*(L j:ℤ)*V j*i*x) h
  dsimp at h₁
  linarith

theorem paired_swap (j : ℕ) (i l : ℤ) :
    Paired j (phase j i (-l)) (phase j i l) := by
  simpa using paired_phase j i (-l)

def Cyclic (p : ℤ) (f : ℤ → ℝ) : Prop := ∀ x y, p ∣ x-y → f x = f y

lemma on_vertical {f : ℤ → ℝ} (per : Cyclic (P j) f) (odd : ∀ x, f (-x) = - f x)
    {i : ℤ} (hi : i = 0 ∨ i = W j) (l : ℤ) :
    f (phase j i l) + f (phase j i (-l)) = 0 := by
  have hp : P j ∣ phase j i l - -phase j i (-l) := by
    rcases hi with rfl|rfl
    · simp [phase]
    · refine ⟨L j,?_⟩
      rw [area]
      unfold phase
      ring
  rw [per _ _ hp,odd,neg_add_cancel]

lemma on_horizontal {f : ℤ → ℝ} (per : Cyclic (P j) f)
    {l : ℤ} (hl : l = 0 ∨ l = V j) (i : ℤ) :
    f (phase j i l) - f (phase j i (-l)) = 0 := by
  apply sub_eq_zero.mpr
  apply per
  rcases hl with rfl|rfl
  · simp
  · refine ⟨-(H j:ℤ),?_⟩
    rw [area]
    unfold phase
    ring

end Separation.Square.InfiniteJumps.Grid
