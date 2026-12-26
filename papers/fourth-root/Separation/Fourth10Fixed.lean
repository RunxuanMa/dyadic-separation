import Separation.Fourth10Data

/-! # Left-inverse witnesses for the forced coordinates

Each certificate is checked by exact columnwise summation. The conclusion
therefore holds for arbitrary real velocities, including irrational ones.
-/
namespace Separation.Fourth.Example10
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def l0_0 : Cert 10 := [
    ((1, 0), .side 0 (0, false))]
private theorem c0_0 : certifies data.P data.first 0 0 1 l0_0 := by decide +kernel

private def l0_1 : Cert 10 := [
    ((1, 0), .side 0 (1, false))]
private theorem c0_1 : certifies data.P data.first 0 1 1 l0_1 := by decide +kernel

private def l1_0 : Cert 10 := [
    ((1, 0), .side 1 (0, false))]
private theorem c1_0 : certifies data.P data.first 1 0 1 l1_0 := by decide +kernel

private def l1_1 : Cert 10 := [
    ((3, 3), .edge 0 2),
    ((3, 1), .edge 1 2),
    ((0, 1), .edge 1 3),
    ((-3, -1), .edge 1 4),
    ((3, 1), .edge 2 4),
    ((3, 1), .edge 3 4),
    ((6, 0), .side 0 (0, false)),
    ((12, 6), .side 0 (1, false)),
    ((-6, 0), .side 1 (0, false)),
    ((6, 6), .side 3 (1, true))]
private theorem c1_1 : certifies data.P data.first 1 1 6 l1_1 := by decide +kernel

private def l2_0 : Cert 10 := [
    ((-12, -6), .edge 0 2),
    ((-6, -2), .edge 1 2),
    ((-3, -2), .edge 1 3),
    ((9, 5), .edge 1 4),
    ((-9, -5), .edge 2 4),
    ((-9, -5), .edge 3 4),
    ((-6, -6), .side 0 (0, false)),
    ((-30, -18), .side 0 (1, false)),
    ((18, 6), .side 1 (0, false)),
    ((-30, -18), .side 3 (1, true))]
private theorem c2_0 : certifies data.P data.first 2 0 12 l2_0 := by decide +kernel

private def l2_1 : Cert 10 := [
    ((0, 6), .edge 0 2),
    ((6, -2), .edge 1 2),
    ((0, 1), .edge 1 3),
    ((-3, -1), .edge 1 4),
    ((3, 1), .edge 2 4),
    ((3, 1), .edge 3 4),
    ((18, -6), .side 0 (0, false)),
    ((18, 6), .side 0 (1, false)),
    ((-18, 6), .side 1 (0, false)),
    ((6, 6), .side 3 (1, true))]
private theorem c2_1 : certifies data.P data.first 2 1 12 l2_1 := by decide +kernel

private def l3_0 : Cert 10 := [
    ((3, 3), .edge 0 2),
    ((3, 1), .edge 1 2),
    ((3, 1), .edge 1 3),
    ((-3, -1), .edge 1 4),
    ((3, 1), .edge 2 4),
    ((3, 1), .edge 3 4),
    ((6, 0), .side 0 (0, false)),
    ((12, 6), .side 0 (1, false)),
    ((12, 6), .side 3 (1, true))]
private theorem c3_0 : certifies data.P data.first 3 0 6 l3_0 := by decide +kernel

private def l3_1 : Cert 10 := [
    ((-1, 0), .side 3 (1, true))]
private theorem c3_1 : certifies data.P data.first 3 1 1 l3_1 := by decide +kernel

private def l4_0 : Cert 10 := [
    ((-6, 0), .edge 0 2),
    ((0, -2), .edge 1 2),
    ((0, -1), .edge 1 3),
    ((3, 3), .edge 1 4),
    ((0, -2), .edge 2 4),
    ((-3, -1), .edge 3 4),
    ((6, -6), .side 0 (0, false)),
    ((-6, -6), .side 0 (1, false)),
    ((6, 6), .side 1 (0, false)),
    ((-6, -6), .side 3 (1, true))]
private theorem c4_0 : certifies data.P data.first 4 0 12 l4_0 := by decide +kernel

private def l4_1 : Cert 10 := [
    ((-6, 0), .edge 0 2),
    ((0, -2), .edge 1 2),
    ((-3, 0), .edge 1 3),
    ((3, 1), .edge 1 4),
    ((0, -2), .edge 2 4),
    ((-3, -3), .edge 3 4),
    ((6, -6), .side 0 (0, false)),
    ((-6, -6), .side 0 (1, false)),
    ((-6, 6), .side 1 (0, false)),
    ((-18, -6), .side 3 (1, true))]
private theorem c4_1 : certifies data.P data.first 4 1 12 l4_1 := by decide +kernel

private def l6_0 : Cert 10 := [
    ((0, 6), .edge 0 2),
    ((6, 0), .edge 1 2),
    ((3, 2), .edge 1 3),
    ((-3, -1), .edge 1 4),
    ((6, 0), .edge 2 4),
    ((3, 1), .edge 3 4),
    ((0, 2), .edge 3 6),
    ((3, -1), .edge 4 6),
    ((18, -6), .side 0 (0, false)),
    ((18, 6), .side 0 (1, false)),
    ((-6, 6), .side 1 (0, false)),
    ((18, 6), .side 3 (1, true))]
private theorem c6_0 : certifies data.P data.first 6 0 12 l6_0 := by decide +kernel

private def l6_1 : Cert 10 := [
    ((-12, -6), .edge 0 2),
    ((-6, -4), .edge 1 2),
    ((-6, -3), .edge 1 3),
    ((9, 5), .edge 1 4),
    ((-6, -4), .edge 2 4),
    ((-9, -5), .edge 3 4),
    ((0, -2), .edge 3 6),
    ((3, 1), .edge 4 6),
    ((-6, -6), .side 0 (0, false)),
    ((-30, -18), .side 0 (1, false)),
    ((6, 6), .side 1 (0, false)),
    ((-42, -18), .side 3 (1, true))]
private theorem c6_1 : certifies data.P data.first 6 1 12 l6_1 := by decide +kernel

private def l9_0 : Cert 10 := [
    ((-1, 0), .side 9 (0, true))]
private theorem c9_0 : certifies data.P data.first 9 0 1 l9_0 := by decide +kernel

private def l9_1 : Cert 10 := [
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
    ((12, 6), .side 9 (0, true))]
private theorem c9_1 : certifies data.P data.first 9 1 6 l9_1 := by decide +kernel

theorem checked : Checked data := by
  refine ⟨contacts_ok,walls_ok,support_ok,first_ok,second_ok,?_⟩
  intro v h i hi
  fin_cases i
  · exact plane_zero (certifies_sound c0_0 h) (certifies_sound c0_1 h)
  · exact plane_zero (certifies_sound c1_0 h) (certifies_sound c1_1 h)
  · exact plane_zero (certifies_sound c2_0 h) (certifies_sound c2_1 h)
  · exact plane_zero (certifies_sound c3_0 h) (certifies_sound c3_1 h)
  · exact plane_zero (certifies_sound c4_0 h) (certifies_sound c4_1 h)
  · exact (by decide : ¬ data.fixed 5) hi |>.elim
  · exact plane_zero (certifies_sound c6_0 h) (certifies_sound c6_1 h)
  · exact (by decide : ¬ data.fixed 7) hi |>.elim
  · exact (by decide : ¬ data.fixed 8) hi |>.elim
  · exact plane_zero (certifies_sound c9_0 h) (certifies_sound c9_1 h)

end Separation.Fourth.Example10
