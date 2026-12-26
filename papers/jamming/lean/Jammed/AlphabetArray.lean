import Jammed.AlphabetSockets
import Jammed.AlphabetPhysical

/-! # Every independent dodecagonal filling on the finite square arrays

The count concerns actual configurations in the unit square, with
unlabelled disks and the full square symmetry group factored out.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset Jammed.Population

/-- Any admissible layout of optional cells admits the entire alphabet on
those cells and on all interior grid vertices. -/
theorem array_inventory {m : ℕ} (hm : 0 < m) {U : Finset Node}
    (hU : U ⊆ rect m m) (hl : Layout m (cuts U)) (k : ℕ) :
    InventoryBound m (m^2-U.card) ((m-1)^2+U.card)
      (16*m^2+4*m+7*(m^2-U.card)) k := by
  rw [← required_card hU,← free_card]
  let B := required m U
  let K (q : Fin B.card → Bool) := packing m B (word B q)
  have hi : Function.Injective K := by
    intro q p he
    funext i
    obtain ⟨s,hs⟩ := B.equivFin.surjective i
    have e := Plane.recover he s.property
    simp [word,s.property,hs] at e
    exact e
  have hk (q : Fin B.card → Bool) : Sound m (K q) ∧ (K q).card = 16*m^2+4*m+7*B.card := by
    constructor
    · apply Plane.sound hm hl
      · exact fun s hs => all_legal hU s (mem_union_left _ hs)
      · intro i hi j hj hn
        have hs : (false,i,j) ∈ B := mem_required.mpr ⟨rfl,⟨hi,hj⟩,hn⟩
        exact ⟨hs,q (B.equivFin ⟨_,hs⟩),by simp [word,hs]⟩
    · unfold K
      rw [packing_card]
      have hB (s : Socket) (hs : s ∈ B) : word B q s ≠ none := by simp [word,hs]
      rw [sum_congr (s₁ := B) rfl (g := fun _ => (7:ℕ)) (fun i hi => if_neg (hB i hi))]
      simp only [sum_const,smul_eq_mul]
      ring
  exact physical_bound K _ hi (fun q => free_sites hU (word B q)) hk hm (by positivity) k

/-- At a prescribed excess population k the checkerboard realizes
2^F [X^k](1+40X⁴+93X⁵+38X⁶+2X⁷)^H choices before removing symmetries. -/
theorem checkerboard_inventory {m : ℕ} (hm : 0 < m) (k : ℕ) :
    InventoryBound m (Board.F m) (Board.H m) (Board.base m) k := by
  have hU : opened m ⊆ rect m m := filter_subset _ _
  have hq : (opened m).card = Board.Q m := Board.card_open_range m
  have h := array_inventory hm hU (chess_layout m) k
  rw [hq] at h
  exact h

theorem original_inventory {m : ℕ} (hm : 0 < m) (k : ℕ) :
    InventoryBound m (m^2) ((m-1)^2) (23*m^2+4*m) k := by
  have hl : Layout m (cuts ∅) := by constructor <;> simp [cuts]
  have h := array_inventory hm (empty_subset _) hl k
  simp only [card_empty,Nat.sub_zero,Nat.add_zero] at h
  rwa [show 23*m^2+4*m = 16*m^2+4*m+7*m^2 by ring]

end Jammed.Plane.Alphabet
