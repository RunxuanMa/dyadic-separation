import Jammed.ExpandedMaskAxis

/-! # A reflected phase for each compulsory wheel -/

namespace Jammed.Plane.Expanded
open Angular

def paint (m : ℕ) (w : Socket → Bool) (x y : ℕ × Bool) : Option Bool :=
  let s : Socket := (false,x.1,y.1)
  if s ∈ required m (opened m) then some (if x.2 = y.2 then w s else !(w s)) else none

/-- Even parity consists of junctions, left available for the independent
fillings. Odd parity is addressed in the two wall coordinates. -/
def stamp (m : ℕ) (w : Socket → Bool) (i j : ℤ) : Option Bool :=
  if (i+j)%2 = 1 then
    paint m w (MaskAxis.read m ((i+j)/2)) (MaskAxis.read m ((i-j)/2))
  else none

private theorem flip_y (m : ℕ) (w : Socket → Bool) (x y : ℕ × Bool) :
    paint m w x (y.1,!y.2) = (paint m w x y).map Bool.not := by
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  by_cases hs : (false,a,b) ∈ required m (opened m) <;>
    cases x <;> cases y <;> simp [paint,hs]

private theorem flip_both (m : ℕ) (w : Socket → Bool) (x y : ℕ × Bool) :
    paint m w (x.1,!x.2) (y.1,!y.2) = paint m w x y := by
  rcases x with ⟨a,x⟩
  rcases y with ⟨b,y⟩
  cases x <;> cases y <;> simp [paint]

variable {m : ℕ}

theorem stamp_swap (hm : 3 ≤ m) (w : Socket → Bool) (i j : ℤ) :
    stamp m w j i = (stamp m w i j).map Bool.not := by
  unfold stamp
  rw [add_comm j i]
  split
  · rw [show (j-i)/2 = -((i-j)/2)-1 by omega,MaskAxis.mirror hm,flip_y]
  · rfl

theorem stamp_neg (hm : 3 ≤ m) (w : Socket → Bool) (i j : ℤ) :
    stamp m w (-i) (-j) = stamp m w i j := by
  unfold stamp
  rw [show (-i + -j)%2 = (i+j)%2 by omega]
  split
  · rw [show (-i + -j)/2 = -((i+j)/2)-1 by omega,
      show (-i - -j)/2 = -((i-j)/2)-1 by omega,MaskAxis.mirror hm,MaskAxis.mirror hm,flip_both]
  · rfl

theorem stamp_pp (_hm : 3 ≤ m) (w : Socket → Bool) (i j : ℤ) :
    stamp m w (i+2*m) (j+2*m) = stamp m w i j := by
  unfold stamp
  rw [show (i+2*m+(j+2*m))%2 = (i+j)%2 by omega,
    show (i+2*m+(j+2*m))/2 = (i+j)/2+2*m by omega,MaskAxis.period,
    show i+2*m-(j+2*m) = i-j by omega]

theorem stamp_pm (_hm : 3 ≤ m) (w : Socket → Bool) (i j : ℤ) :
    stamp m w (i+2*m) (j-2*m) = stamp m w i j := by
  unfold stamp
  rw [show i+2*m+(j-2*m) = i+j by omega,
    show (i+2*m-(j-2*m))/2 = (i-j)/2+2*m by omega,MaskAxis.period]

theorem stamp_odd (_hm : 3 ≤ m) (w : Socket → Bool) (i j : ℤ)
    (hs : stamp m w i j ≠ none) : (i+j)%2 = 1 := by
  by_contra hn
  exact hs (if_neg hn)

end Jammed.Plane.Expanded
