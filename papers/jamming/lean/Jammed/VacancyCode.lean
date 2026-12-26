import Jammed.VacancyCount

/-! # Independently deletable sites selected by binary parity words -/

namespace Jammed.Vacancy
open Finset

variable {d u : ℕ} {C : Finset (Point d)} {p q : Point d}

/-- The words belong to the even binary cube and no two differ in exactly two bits. -/
structure Code (C : Finset (Point d)) : Prop where
  sub : C ⊆ full d 1
  apart : ∀ p ∈ C, ∀ q ∈ C, ∀ i j, i ≠ j →
    (∀ z, (p z ≠ q z ↔ z = i ∨ z = j)) → False

theorem singleton_code (d : ℕ) : Code ({0} : Finset (Point d)) := by
  constructor
  · intro p hp
    obtain rfl := mem_singleton.mp hp
    simp [mem_full]
  intro p hp q hq i j _ h
  obtain rfl := mem_singleton.mp hp
  obtain rfl := mem_singleton.mp hq
  exact ((h i).mpr (Or.inl rfl)) rfl

lemma Code.card_le (hC : Code C) (hd : 0 < d) : C.card ≤ mass d := by
  have hh := full_odd hd 0
  simp only [Nat.mul_zero, Nat.zero_add, one_pow, mul_one] at hh
  exact (card_le_card hC.sub).trans_eq hh

/-- Choose the site of parity `w` in a protected two-by-two-by-... block. -/
def cell (x : Point d × (Fin d → Fin u)) : Point d :=
  fun z => 2 * (((x.2 z).val : ℤ) + 1) + x.1 z

def candidates (C : Finset (Point d)) (u : ℕ) : Finset (Point d) :=
  (C ×ˢ (univ : Finset (Fin d → Fin u))).image cell

lemma cell_parity (hp : p ∈ full d 1) (x : Fin d → Fin u) (z : Fin d) :
    cell (p,x) z % 2 = p z := by
  have h := (mem_full.mp hp).1 z
  simp only [cell]
  omega

theorem card_candidates (hC : Code C) (u : ℕ) :
    (candidates C u).card = C.card * u^d := by
  unfold candidates
  rw [card_image_iff.mpr, card_product, card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin]
  rintro ⟨p,x⟩ hp ⟨q,y⟩ hq he
  have h₁ : p ∈ full d 1 := hC.sub (mem_product.mp hp).1
  have h₂ : q ∈ full d 1 := hC.sub (mem_product.mp hq).1
  have hpq : p = q := by
    funext z
    rw [← cell_parity h₁ x z, he, cell_parity h₂ y z]
  subst q
  congr 1
  funext z
  have h := congrFun he z
  simp only [cell] at h
  exact Fin.ext (by omega)

private lemma cell_deep (hp : p ∈ full d 1) (x : Fin d → Fin u) (z : Fin d) :
    2 ≤ cell (p,x) z ∧ cell (p,x) z + 2 ≤ side u := by
  have hh := (mem_full.mp hp).1 z
  have hl := (x z).isLt
  simp only [cell, side, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  omega

private lemma cell_full (hp : p ∈ full d 1) (x : Fin d → Fin u) :
    cell (p,x) ∈ full d (side u) := by
  rw [mem_full]
  constructor
  · intro z
    have := cell_deep hp x z
    omega
  rw [sum_int_mod]
  simp only [cell_parity hp]
  exact (mem_full.mp hp).2

/-- The entire code-selected family can be removed in one operation. -/
theorem candidates_independent (hC : Code C) (u : ℕ) :
    Independent (side u) (candidates C u) := by
  constructor
  · intro p hp
    obtain ⟨⟨w,x⟩, hw, rfl⟩ := mem_image.mp hp
    exact cell_full (hC.sub (mem_product.mp hw).1) x
  · intro p hp
    obtain ⟨⟨w,x⟩, hw, rfl⟩ := mem_image.mp hp
    exact cell_deep (hC.sub (mem_product.mp hw).1) x
  intro p hp i j hij a b ha hb hq
  obtain ⟨⟨w,x⟩, hw, rfl⟩ := mem_image.mp hp
  obtain ⟨⟨w',y⟩, hw', he⟩ := mem_image.mp hq
  have hp' : w ∈ C := (mem_product.mp hw).1
  have hq' : w' ∈ C := (mem_product.mp hw').1
  apply hC.apart _ hp' _ hq' i j hij
  intro z
  have hh := cell_parity (hC.sub hq') y z
  rw [he] at hh
  have h := cell_parity (hC.sub hp') x z
  by_cases hzi : z = i
  · subst z
    rw [step_left hij] at hh
    unfold sign at ha
    omega
  by_cases hzj : z = j
  · subst z
    rw [step_right hij] at hh
    unfold sign at hb
    omega
  rw [step_else hzi hzj] at hh
  omega

end Jammed.Vacancy
