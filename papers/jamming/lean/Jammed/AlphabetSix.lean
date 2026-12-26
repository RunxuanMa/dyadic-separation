import Jammed.AlphabetOrder

/-! # The two possible hollow rings

Closure under a positive contact step forces at least six indices.
The gap bounds allow at most six, and a six-tip pattern has every gap
equal to two. The orientations are counted in the gap enumeration.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset Jammed.Population

private def six (i : Index) : Finset Index :=
  {i, jump i, jump (jump i), jump (jump (jump i)),
    jump (jump (jump (jump i))), jump (jump (jump (jump (jump i))))}

private theorem six_card : ∀ i, (six i).card = 6 := by decide +kernel

theorem closed_pattern {U : Finset Index} (h : Spaced U) (hc : Closed U)
    (hu : U.Nonempty) : ∃ p : Gaps.Pattern 5, Gaps.tips p = U := by
  obtain ⟨i,hi⟩ := hu
  have h₁ := hc _ hi
  have h₂ := hc _ h₁
  have h₃ := hc _ h₂
  have h₄ := hc _ h₃
  have h₅ := hc _ h₄
  have sub : six i ⊆ U := insert_subset hi (insert_subset h₁ (insert_subset h₂
    (insert_subset h₃ (insert_subset h₄ (singleton_subset_iff.mpr h₅)))))
  have hcard := card_le_card sub
  have hr : Reach U := ⟨⟨_,hi⟩,fun j hj => ⟨_,hc j hj,jump_ahead j⟩⟩
  obtain ⟨k,p,rfl⟩ := order_pattern h hr
  rw [six_card,Gaps.card_tips] at hcard
  have hsize := Gaps.size_bounds p
  obtain rfl : k = 5 := by omega
  exact ⟨p,rfl⟩

theorem pattern_closed (p : Gaps.Pattern 5) : Closed (Gaps.tips p) := by
  have h₀ : (p.pos 0).val + 2 ≤ (p.pos 1).val := (p.adjacent 0).1
  have h₁ : (p.pos 1).val + 2 ≤ (p.pos 2).val := (p.adjacent 1).1
  have h₂ : (p.pos 2).val + 2 ≤ (p.pos 3).val := (p.adjacent 2).1
  have h₃ : (p.pos 3).val + 2 ≤ (p.pos 4).val := (p.adjacent 3).1
  have h₄ : (p.pos 4).val + 2 ≤ (p.pos 5).val := (p.adjacent 4).1
  have h₅ : (p.pos 5).val + 2 ≤ (p.pos 0).val + 12 := p.closing.1
  intro i hi
  obtain ⟨a,_,rfl⟩ := mem_image.mp hi
  apply mem_image.mpr
  have h : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  rcases h a with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1,mem_univ _,Fin.ext (by simp only [jump]; omega)⟩
  · exact ⟨2,mem_univ _,Fin.ext (by simp only [jump]; omega)⟩
  · exact ⟨3,mem_univ _,Fin.ext (by simp only [jump]; omega)⟩
  · exact ⟨4,mem_univ _,Fin.ext (by simp only [jump]; omega)⟩
  · exact ⟨5,mem_univ _,Fin.ext (by simp only [jump]; omega)⟩
  · exact ⟨0,mem_univ _,Fin.ext (by simp only [jump]; omega)⟩

end Jammed.Plane.Alphabet
