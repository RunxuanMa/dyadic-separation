import Separation.Fourth16Table

/-! # 16-point square, exact coordinates and positive stress certificates

Positions and side length have been multiplied by 2√2 so every entry lies
in ℤ[√3]. The squared threshold before division by the side length is 8.
-/
namespace Separation.Fourth.Example16
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def data : Table 16 where
  P := ![((0, 0), (0, 0)), ((0, 0), (4, 0)), ((0, 0), (6, 2)), ((-1, 1), (5, 1)), ((2, 0), (2, 0)), ((1, 1), (3, 1)), ((1, 1), (7, 1)), ((4, 0), (0, 0)), ((3, 1), (1, 1)), ((2, 2), (6, 2)), ((5, 1), (-1, 1)), ((5, 1), (3, 1)), ((4, 2), (4, 2)), ((6, 2), (0, 0)), ((6, 2), (2, 2)), ((6, 2), (6, 2))]
  L := (6, 2)
  fixed := fun i => decide (i ≠ 5)
  u := ![((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((1, 0), (1, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0)), ((0, 0), (0, 0))]
  v := ![((0, 0), (0, 0)), ((0, 0), (32, 0)), ((0, 0), (0, 0)), ((32, 16), (16, 0)), ((-16, 0), (16, 0)), ((0, 0), (0, 0)), ((16, 0), (32, 16)), ((-32, 0), (0, 0)), ((-24, 8), (8, -8)), ((32, 0), (0, 0)), ((-2, 0), (0, 0)), ((8, -8), (-24, 8)), ((16, 0), (-16, 0)), ((-1, 0), (1, 0)), ((0, 0), (-32, 0)), ((0, 0), (0, 0))]
  first := [
    ((3, 0), .edge 0 4),
    ((0, 4), .edge 1 3),
    ((6, 2), .edge 1 4),
    ((6, 2), .edge 2 3),
    ((3, -1), .edge 2 6),
    ((3, 1), .edge 3 5),
    ((3, -1), .edge 3 6),
    ((6, 1), .edge 4 7),
    ((0, 2), .edge 4 8),
    ((3, 1), .edge 5 8),
    ((-3, 3), .edge 6 9),
    ((0, 2), .edge 7 8),
    ((3, 1), .edge 7 10),
    ((3, 1), .edge 8 10),
    ((6, 0), .edge 8 11),
    ((3, 0), .edge 9 12),
    ((3, 3), .edge 10 13),
    ((0, 2), .edge 11 12),
    ((0, 2), .edge 11 14),
    ((3, -1), .edge 12 14),
    ((3, 0), .edge 12 15),
    ((6, 0), .side 0 (0, false)),
    ((6, 0), .side 0 (1, false)),
    ((24, 0), .side 1 (0, false)),
    ((0, 6), .side 2 (0, false)),
    ((6, 12), .side 2 (1, true)),
    ((18, 6), .side 7 (1, false)),
    ((18, -6), .side 9 (1, true)),
    ((12, 6), .side 13 (0, true)),
    ((6, 0), .side 13 (1, false)),
    ((12, 0), .side 14 (0, true)),
    ((6, 0), .side 15 (0, true)),
    ((6, 0), .side 15 (1, true))]
  second := [
    ((3, 0), .edge 0 4),
    ((-3, 3), .edge 1 3),
    ((3, 0), .edge 1 4),
    ((3, -1), .edge 2 3),
    ((3, -1), .edge 2 6),
    ((3, -1), .edge 3 6),
    ((3, -1), .edge 4 7),
    ((0, 2), .edge 4 8),
    ((-3, 3), .edge 6 9),
    ((0, 2), .edge 7 8),
    ((6, 0), .edge 8 11),
    ((3, 0), .edge 9 12),
    ((0, 2), .edge 11 12),
    ((0, 2), .edge 11 14),
    ((3, -1), .edge 12 14),
    ((3, 0), .edge 12 15),
    ((6, 0), .side 0 (0, false)),
    ((6, 0), .side 0 (1, false)),
    ((18, -6), .side 1 (0, false)),
    ((-6, 6), .side 2 (0, false)),
    ((-6, 6), .side 2 (1, true)),
    ((12, 0), .side 7 (1, false)),
    ((18, -6), .side 9 (1, true)),
    ((12, 0), .side 14 (0, true)),
    ((6, 0), .side 15 (0, true)),
    ((6, 0), .side 15 (1, true))]
  leave := (1, 5)
  stay := (0, 4)

theorem contacts_ok : pairCheck data := by decide +kernel
theorem walls_ok : wallCheck data := by decide +kernel
theorem support_ok : sourceCheck data := by decide +kernel
theorem first_ok : isStress data.P data.first := by decide +kernel
theorem second_ok : isStress data.P data.second := by decide +kernel

end Separation.Fourth.Example16
