import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-! # Parity masks for shifted layers

A vertical step in direction `b` toggles precisely the horizontal coordinates
in `E b`.  The weighted parity condition ensures separation when the vertical
pitch exceeds one half. The second alternative is useful for the repeated
two-coordinate mask, whose pitch is larger still.
-/

namespace Jammed.Layers
open Finset

variable {t s w : ℕ}

/-- Count incidences at a horizontal coordinate, using the selected vertical axes. -/
def incidences (E : Fin s → Finset (Fin t)) (S : Finset (Fin s)) (a : Fin t) : ℕ :=
  ∑ b ∈ S, if a ∈ E b then 1 else 0

/-- Horizontal coordinates toggled by a parity difference with support `S`. -/
def swing (E : Fin s → Finset (Fin t)) (S : Finset (Fin s)) : Finset (Fin t) :=
  univ.filter fun a => incidences E S a % 2 ≠ 0

@[simp] theorem swing_singleton (E : Fin s → Finset (Fin t)) (b : Fin s) :
    swing E {b} = E b := by
  ext a
  simp only [swing, mem_filter, incidences, sum_singleton]
  by_cases ha : a ∈ E b <;> simp [ha]

/-- A checkable sufficient condition on the masks. -/
structure Cover (E : Fin s → Finset (Fin t)) (w : ℕ) : Prop where
  pos : 0 < w
  axes : 0 < s
  weight : ∀ b, (E b).card = w
  covers : ∀ a, ∃ b, a ∈ E b
  distance : ∀ S : Finset (Fin s), S.Nonempty →
    4*w ≤ S.card*w + 3*(swing E S).card ∨ (w ≤ 2 ∧ 2 ≤ S.card)

theorem Cover.horizontal {E : Fin s → Finset (Fin t)} (C : Cover E w) : 0 < t := by
  have h := (E ⟨0, C.axes⟩).card_le_univ
  rw [C.weight, Fintype.card_fin] at h
  exact C.pos.trans_le h

/-- One vertical axis, shifted in every horizontal coordinate. -/
theorem one_axis {t : ℕ} (ht : 0 < t) :
    Cover (fun _ : Fin 1 => (univ : Finset (Fin t))) t := by
  refine ⟨ht, by decide, by simp, fun _ => ⟨0, mem_univ _⟩, ?_⟩
  intro S hS
  have hu := S.card_le_univ
  rw [Fintype.card_fin] at hu
  obtain ⟨b, rfl⟩ := card_eq_one.mp (le_antisymm hu (card_pos.mpr hS))
  left
  simp only [card_singleton, swing_singleton, card_univ, Fintype.card_fin]
  omega

/-- Two horizontal coordinates shifted together in every vertical direction. -/
theorem repeated_pair {s : ℕ} (hs : 0 < s) :
    Cover (fun _ : Fin s => (univ : Finset (Fin 2))) 2 := by
  refine ⟨by decide, hs, by simp, fun _ => ⟨⟨0, hs⟩, mem_univ _⟩, ?_⟩
  intro S hS
  by_cases h : 2 ≤ S.card
  · exact Or.inr ⟨le_rfl, h⟩
  have hp := card_pos.mpr hS
  obtain ⟨b, rfl⟩ := card_eq_one.mp (by omega : S.card = 1)
  left
  simp

theorem swing_parity {E : Fin s → Finset (Fin t)} (hw : ∀ b, (E b).card = w)
    (S : Finset (Fin s)) : (swing E S).card % 2 = (S.card * w) % 2 := by
  have total : ∑ a, incidences E S a = S.card * w := by
    unfold incidences
    rw [sum_comm]
    simp [hw]
  have count : ∑ a, incidences E S a % 2 = (swing E S).card := by
    have e (a : Fin t) : incidences E S a % 2 =
        (if incidences E S a % 2 ≠ 0 then (1 : ℕ) else 0) := by
      split <;> omega
    rw [sum_congr (s₁ := univ) rfl (fun a _ => e a), sum_boole, Nat.cast_id]
    rfl
  rw [← count, ← sum_nat_mod, total]

/-- Distinct triples give a systematic binary code of minimum distance at least four. -/
theorem triples {E : Fin s → Finset (Fin t)} (hs : 0 < s)
    (hw : ∀ b, (E b).card = 3) (hc : ∀ a, ∃ b, a ∈ E b)
    (hi : Function.Injective E) : Cover E 3 := by
  refine ⟨by decide, hs, hw, hc, ?_⟩
  intro S hS
  left
  have hp := card_pos.mpr hS
  have hm := swing_parity hw S
  by_cases h1 : S.card = 1
  · obtain ⟨b, rfl⟩ := card_eq_one.mp h1
    simp [hw]
  by_cases h2 : S.card = 2
  · have hne : swing E S ≠ ∅ := by
      obtain ⟨b, c, hbc, rfl⟩ := card_eq_two.mp h2
      intro he
      apply hbc
      apply hi
      ext a
      have ha : a ∉ swing E {b, c} := he ▸ notMem_empty _
      simp only [swing, mem_filter, incidences, sum_insert (notMem_singleton.mpr hbc),
        sum_singleton] at ha
      by_cases hb : a ∈ E b <;> by_cases hc' : a ∈ E c <;>
        simp [hb, hc'] at ha ⊢
    have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    omega
  omega

/-- The four complementary triples in four horizontal coordinates. -/
def octet (b : Fin 4) : Finset (Fin 4) := univ.erase b

theorem octet_cover : Cover octet 3 := by
  apply triples (by decide)
  · intro b
    simp [octet, card_erase_of_mem]
  · intro a
    obtain ⟨b, h⟩ := exists_ne a
    exact ⟨b, by simp [octet, h.symm]⟩
  · intro b c he
    by_contra h
    have hb : b ∈ octet c := by simp [octet, h]
    rw [← he] at hb
    simp [octet] at hb

end Jammed.Layers
