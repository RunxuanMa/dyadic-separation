import Separation.Fourth16Table

/-! # 10-point square, exact coordinates and positive stress certificates

Positions and side length have been multiplied by 2√2 so every entry lies
in ℤ[√3]. The squared threshold before division by the side length is 8.
-/
namespace Separation.Fourth.Example10
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def data : Table 10 where
  P := ![((0, 0), (0, 0)), ((0, 0), (2, 2)), ((-1, 1), (1, 1)), ((2, 0), (4, 2)), ((1, 1), (3, 1)), ((3, 1), (1, 1)), ((3, 1), (5, 1)), ((2, 2), (0, 0)), ((4, 2), (2, 0)), ((4, 2), (4, 2))]
  L := (4, 2)
  fixed := fun i => decide (i ≠ 5) && decide (i ≠ 7) && decide (i ≠ 8)
  u := ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((1, -1), (1, -1)), ((0, 0), (0, 0)), ((2, 0), (0, 0)), ((0, 0), (2, 0)), ((0, 0), (0, 0))]
  v := ![((0, 0), (0, 0)), ((0, 0), (-4, 2)), ((1, 0), (-2, 1)), ((-4, 2), (0, 0)), ((-1, 1), (0, 0)), ((0, 0), (0, 0)), ((-2, 1), (1, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0))]
  first := [
    ((6, 6), .edge 0 2),
    ((6, 2), .edge 1 2),
    ((9, 3), .edge 1 3),
    ((0, 2), .edge 1 4),
    ((6, 2), .edge 2 4),
    ((0, 2), .edge 3 4),
    ((6, 2), .edge 3 6),
    ((6, 0), .edge 4 5),
    ((6, 2), .edge 4 6),
    ((0, 2), .edge 5 7),
    ((0, 2), .edge 5 8),
    ((6, 6), .edge 6 9),
    ((3, -1), .edge 7 8),
    ((12, 0), .side 0 (0, false)),
    ((24, 12), .side 0 (1, false)),
    ((24, 12), .side 1 (0, false)),
    ((24, 12), .side 3 (1, true)),
    ((12, 0), .side 7 (1, false)),
    ((12, 0), .side 8 (0, true)),
    ((24, 12), .side 9 (0, true)),
    ((12, 0), .side 9 (1, true))]
  second := [
    ((3, 3), .edge 0 2),
    ((3, 1), .edge 1 2),
    ((3, 2), .edge 1 3),
    ((3, 1), .edge 2 4),
    ((3, 1), .edge 3 6),
    ((3, 1), .edge 4 6),
    ((3, 3), .edge 6 9),
    ((6, 0), .side 0 (0, false)),
    ((12, 6), .side 0 (1, false)),
    ((6, 6), .side 1 (0, false)),
    ((6, 6), .side 3 (1, true)),
    ((12, 6), .side 9 (0, true)),
    ((6, 0), .side 9 (1, true))]
  leave := (4, 5)
  stay := (0, 2)

theorem contacts_ok : pairCheck data := by decide +kernel
theorem walls_ok : wallCheck data := by decide +kernel
theorem support_ok : sourceCheck data := by decide +kernel
theorem first_ok : isStress data.P data.first := by decide +kernel
theorem second_ok : isStress data.P data.second := by decide +kernel

end Separation.Fourth.Example10
