import Jammed.Surd

/-! # Tile coordinates

0–19 are on the frame. The hub is 26, with spokes to 20–25 or to
40–45 (the mirror image). Tags 27–39 refer to the cavity at a grid
vertex, with hub 27. A point shared by two cells gets just one address
in the global point set. The redundant local tags 8, 10, 13, 15 serve
only to describe the cell.
-/

namespace Jammed.Plane

def sideZ : Z := (8,4)
def centreZ : ZP := ((4,2),(4,2))
def xy : ℕ → ZP
  | 0 => ((0,0),(2,2))
  | 1 => ((1,1),(3,1))
  | 2 => ((3,1),(1,1))
  | 3 => ((2,2),(0,0))
  | 4 => ((4,2),(2,0))
  | 5 => ((6,2),(0,0))
  | 6 => ((5,3),(1,1))
  | 7 => ((7,3),(3,1))
  | 8 => ((8,4),(2,2))
  | 9 => ((6,4),(4,2))
  | 10 => ((8,4),(6,2))
  | 11 => ((7,3),(5,3))
  | 12 => ((5,3),(7,3))
  | 13 => ((6,2),(8,4))
  | 14 => ((4,2),(6,4))
  | 15 => ((2,2),(8,4))
  | 16 => ((3,1),(7,3))
  | 17 => ((1,1),(5,3))
  | 18 => ((0,0),(6,2))
  | 19 => ((2,0),(4,2))
  | 20 => ((3,1),(3,3))
  | 21 => ((5,1),(5,3))
  | 22 => ((6,2),(6,2))
  | 23 => ((5,3),(5,1))
  | 24 => ((3,3),(3,1))
  | 25 => ((2,2),(2,2))
  | 26 => ((4,2),(4,2))
  | 27 => ((0,0),(0,0))
  | 28 => ((1,1),(-1,1))
  | 29 => ((2,0),(2,0))
  | 30 => ((-1,1),(1,1))
  | 31 => ((1,-1),(1,1))
  | 32 => ((-2,0),(2,0))
  | 33 => ((-1,-1),(-1,1))
  | 34 => ((-1,-1),(1,-1))
  | 35 => ((-2,0),(-2,0))
  | 36 => ((1,-1),(-1,-1))
  | 37 => ((-1,1),(-1,-1))
  | 38 => ((2,0),(-2,0))
  | 39 => ((1,1),(1,-1))
  | 40 => ((3,1),(5,1))
  | 41 => ((5,1),(3,1))
  | 42 => ((6,2),(2,2))
  | 43 => ((5,3),(3,3))
  | 44 => ((3,3),(5,3))
  | 45 => ((2,2),(6,2))
  | _ => ((0,0),(0,0))

/-- Twice the profile in the geometric proof. -/
def mode : ℕ → ZP
  | 0 => ((1,1),(-5,-3))
  | 1 => ((1,1),(-5,-3))
  | 2 => ((5,3),(-1,-1))
  | 3 => ((5,3),(-1,-1))
  | 4 => ((5,3),(-1,-1))
  | 5 => ((9,5),(3,1))
  | 6 => ((4,2),(4,2))
  | 7 => ((4,2),(4,2))
  | 8 => ((3,1),(9,5))
  | 9 => ((-1,-1),(5,3))
  | 10 => ((-1,-1),(5,3))
  | 11 => ((-1,-1),(5,3))
  | 12 => ((-5,-3),(1,1))
  | 13 => ((-5,-3),(1,1))
  | 14 => ((-5,-3),(1,1))
  | 15 => ((-9,-5),(-3,-1))
  | 16 => ((-4,-2),(-4,-2))
  | 17 => ((-4,-2),(-4,-2))
  | 18 => ((-3,-1),(-9,-5))
  | 19 => ((1,1),(-5,-3))
  | _ => ((0,0),(0,0))

/-- Local indices of a reflected full tile. -/
def mirror (i : ℕ) : ℕ :=
  if i < 19 then 18 - i else if 20 ≤ i ∧ i < 26 then i+20 else i

def anchors : List ℕ :=
  [0,1,2,3,4,5,6,7,9,11,12,14,16,17,18,19,20,21,22,23,24,25,26,
   27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45]

noncomputable section
def W : ℝ := ev sideZ
def H : ℝ := 2 + r
def P (k : ℕ) : Pt := point (xy k)
def F (k : ℕ) : Pt := point (mode k)
def shift (i j : ℕ) : Pt := (i*W,j*W)
def atTile (i j k : ℕ) : Pt := shift i j + P k

theorem W_eq : W = 8 + 4*r := by norm_num [W, sideZ, ev]
theorem W_gt : 12 < W := by linarith [r_lo, W_eq]
theorem H_pos : 0 < H := by unfold H; linarith [r_lo]

theorem mirror_spec {i : ℕ} (hi : i < 27) :
    P (mirror i) = ((P i).1, W - (P i).2) := by
  have hc : (List.range 27).all (fun j =>
    xy (mirror j) == ((xy j).1, zsub sideZ (xy j).2)) = true := by decide +kernel
  have he := eq_of_beq (List.all_eq_true.mp hc i (List.mem_range.mpr hi))
  unfold P
  rw [he]
  simp [point, W]

end
end Jammed.Plane
