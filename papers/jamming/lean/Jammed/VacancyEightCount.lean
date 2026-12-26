import Jammed.VacancyEightGeometry
import Jammed.VacancyMargins

/-! # Counts for the two cosets

The optional sites consist of the chosen parity classes in the integer
coset together with the whole half-integral coset. Removing any subset
is allowed, including subsets of both kinds simultaneously.
-/

noncomputable section
namespace Jammed.Vacancy.Eight
open Finset

variable {m b n : ℕ} {T C : Finset (Point 8)}

/-- At any side length, every allowed number of deletions. -/
theorem slots (hb : b < m) (hT : Independent m T) :
    SlotBound 8 m ((full 8 m).card + (full 8 b).card) (T.card + (full 8 b).card) := by
  have hs : T.disjSum (full 8 b) ⊆ table m b := by
    rintro (x | z) h
    · exact inl_mem_disjSum.mpr (hT.sub (inl_mem_disjSum.mp h))
    exact inr_mem_disjSum.mpr (inr_mem_disjSum.mp h)
  have hv (D) (hD : D ⊆ T.disjSum (full 8 b)) :
      Jammed.Feasible m 2 (array m b D) ∧ Jammed.Rigid m 2 (array m b D) := by
    have hl : D.toLeft ⊆ T := fun _ hx => inl_mem_disjSum.mp (hD (mem_toLeft.mp hx))
    exact ⟨feasible hb D,rigid hb (Independent.mono hl hT)⟩
  have h : SlotBound 8 m (table m b).card (T.disjSum (full 8 b)).card :=
    slots_count hs point point_injective hv
  simpa only [table,card_disjSum] using h

private lemma full_locked (u : ℕ) :
    Layers.Locked 8 (mass 8*(u+2)^8 + mass 8*(u+1)^8) (radius (side u)) := by
  have hb : 2*u+1 < side u := by unfold side; omega
  have h : Independent (side u) (∅ : Finset Label).toLeft := by
    simpa using empty_independent 8 (side u)
  have hc : (keep (side u) (2*u+1) ∅).card = mass 8*(u+2)^8 + mass 8*(u+1)^8 := by
    rw [keep, sdiff_empty, table, card_disjSum,card_full_side (by decide),full_odd (by decide)]
  exact (realises_image (P := point) (feasible hb ∅) (rigid hb h) hc).locked (radius_pos _)

/-- Decreasing the integer side by two gives a larger-radius competitor. -/
theorem room (u : ℕ) (hn : n ≤ (mass 8+mass 8)*u^8) :
    Layers.Interior 8 n (radius (side u)) := by
  cases u with
  | zero =>
    apply Vacancy.room (by decide)
    simp at hn
    simp [hn]
  | succ u =>
    apply Layers.interior_of_larger (full_locked u) _ (radius_strict (by unfold side; omega))
    apply hn.trans
    rw [add_mul]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) _

/-- At side 2u+3 use integer sites up to that side and half-integral points
with lower corners up to 2u+1. These odd cuts give exact polynomial sizes. -/
theorem supply (hC : Code C) : Supply 8 (mass 8+mass 8) (C.card+mass 8) := by
  refine ⟨Nat.add_le_add_right (hC.card_le (by decide)) _, fun u _ => room u,?_⟩
  intro u
  have hb : 2*u+1 < side u := by unfold side; omega
  have hs := slots hb (candidates_independent hC u)
  rw [card_full_side (by decide), full_odd (by decide), card_candidates hC] at hs
  refine ⟨_,_,hs,?_,?_⟩
  · rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  push_cast
  have hm := Nat.cast_nonneg (α := ℝ) (mass 8)
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ (u:ℝ)+2 by positivity) (add_le_add_left shift_lower (u:ℝ)) 8) hm
  have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Nat.cast_nonneg (α := ℝ) u) (le_add_of_nonneg_right shift_pos.le) 8) hm
  linarith only [h₁,h₂]

end Jammed.Vacancy.Eight
