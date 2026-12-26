import Jammed.Construction
import Jammed.AngularConsensus

/-! # One-coordinate reflection of the checkerboard cell indices

Odd diamond coordinates have the form 2z+1. Reflection negates that
coordinate and sends the integer cell address z to -z-1. The second
component below records whether the local orientation was reversed.
-/

namespace Jammed.Plane.Expanded.MaskAxis

def read (m : ℕ) (z : ℤ) : ℕ × Bool :=
  let r := z % (2*(m:ℤ))
  if r < m then (r.toNat,false) else ((2*(m:ℤ)-1-r).toNat,true)

variable {m : ℕ}

theorem inside {z : ℤ} (hl : 0 ≤ z) (hr : z < m) : read m z = (z.toNat,false) := by
  dsimp only [read]
  rw [Int.emod_eq_of_lt hl (show z < 2*(m:ℤ) by omega)]
  exact if_pos hr

theorem bound (hm : 3 ≤ m) (z : ℤ) : (read m z).1 < m := by
  have hp : 0 < 2*(m:ℤ) := by omega
  have ha := Int.emod_nonneg z hp.ne'
  have hb := Int.emod_lt_of_pos z hp
  dsimp only [read]
  split <;> dsimp <;> omega

theorem period (m : ℕ) (z : ℤ) : read m (z+2*m) = read m z := by
  dsimp only [read]
  rw [Int.add_emod_right]

theorem mirror (hm : 3 ≤ m) (z : ℤ) :
    read m (-z-1) = ((read m z).1,!(read m z).2) := by
  have hp : 0 < 2*(m:ℤ) := by omega
  have ha := Int.emod_nonneg z hp.ne'
  have hb := Int.emod_lt_of_pos z hp
  have he : (-z-1) % (2*(m:ℤ)) = 2*m-1-z%(2*(m:ℤ)) := by
    rw [← Int.add_emod_right (-z-1), show -z-1+2*(m:ℤ) = 2*m-1-z by omega,Int.sub_emod]
    rw [Int.emod_eq_of_lt (show 0 ≤ 2*(m:ℤ)-1 by omega) (by omega)]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  dsimp only [read]
  rw [he]
  split_ifs <;> simp <;> omega

/-- From an interior cell the next folded address changes by exactly one.
The repeated addresses at reflection lines are always boundary cells. -/
theorem neighbor (hm : 3 ≤ m) (z : ℤ)
    (hl : 0 < (read m z).1) (hr : (read m z).1 + 1 < m) :
    (read m (z+1)).1 = (read m z).1 + 1 ∨ (read m z).1 = (read m (z+1)).1 + 1 := by
  have hp : 0 < 2*(m:ℤ) := by omega
  have ha := Int.emod_nonneg z hp.ne'
  have hb := Int.emod_lt_of_pos z hp
  have he : (z+1) % (2*(m:ℤ)) = z%(2*(m:ℤ)) + 1 := by
    rw [← Int.emod_add_emod]
    refine Int.emod_eq_of_lt (by omega) ?_
    dsimp only [read] at hl hr
    split at hl <;> dsimp at hl <;> omega
  dsimp only [read] at hl hr ⊢
  rw [he]
  split_ifs at * <;> dsimp at hl hr ⊢ <;> omega

end Jammed.Plane.Expanded.MaskAxis
