import Separation.Fourth16Data

/-! # Left-inverse witnesses for the forced coordinates

Each certificate is checked by exact columnwise summation. The conclusion
therefore holds for arbitrary real velocities, including irrational ones.
-/
namespace Separation.Fourth.Example16
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def l0_0 : Cert 16 := [
    ((1, 0), .side 0 (0, false))]
private theorem c0_0 : certifies data.P data.first 0 0 1 l0_0 := by decide +kernel

private def l0_1 : Cert 16 := [
    ((1, 0), .side 0 (1, false))]
private theorem c0_1 : certifies data.P data.first 0 1 1 l0_1 := by decide +kernel

private def l1_0 : Cert 16 := [
    ((1, 0), .side 1 (0, false))]
private theorem c1_0 : certifies data.P data.first 1 0 1 l1_0 := by decide +kernel

private def l1_1 : Cert 16 := [
    ((0, 1), .edge 0 4),
    ((-2, 0), .edge 1 3),
    ((2, -1), .edge 1 4),
    ((0, -2), .edge 2 3),
    ((-2, 0), .edge 3 5),
    ((1, -1), .edge 4 7),
    ((2, 0), .edge 4 8),
    ((-2, 0), .edge 5 8),
    ((-2, 0), .edge 7 8),
    ((0, 2), .side 0 (0, false)),
    ((0, 2), .side 0 (1, false)),
    ((6, -4), .side 1 (0, false)),
    ((-6, 2), .side 2 (0, false)),
    ((-6, -2), .side 2 (1, true)),
    ((0, -4), .side 7 (1, false))]
private theorem c1_1 : certifies data.P data.first 1 1 6 l1_1 := by decide +kernel

private def l2_0 : Cert 16 := [
    ((1, 0), .side 2 (0, false))]
private theorem c2_0 : certifies data.P data.first 2 0 1 l2_0 := by decide +kernel

private def l2_1 : Cert 16 := [
    ((-1, 0), .side 2 (1, true))]
private theorem c2_1 : certifies data.P data.first 2 1 1 l2_1 := by decide +kernel

private def l3_0 : Cert 16 := [
    ((3, 2), .edge 0 4),
    ((-1, 1), .edge 1 3),
    ((1, 0), .edge 1 4),
    ((-3, -1), .edge 2 3),
    ((-4, -2), .edge 3 5),
    ((-1, -1), .edge 4 7),
    ((4, 2), .edge 4 8),
    ((-4, -2), .edge 5 8),
    ((-4, -2), .edge 7 8),
    ((6, 4), .side 0 (0, false)),
    ((6, 4), .side 0 (1, false)),
    ((6, -2), .side 1 (0, false)),
    ((0, -2), .side 2 (0, false)),
    ((-6, -4), .side 2 (1, true)),
    ((-12, -8), .side 7 (1, false))]
private theorem c3_0 : certifies data.P data.first 3 0 12 l3_0 := by decide +kernel

private def l3_1 : Cert 16 := [
    ((0, 1), .edge 0 4),
    ((-5, 3), .edge 1 3),
    ((2, -1), .edge 1 4),
    ((3, -5), .edge 2 3),
    ((-2, 0), .edge 3 5),
    ((1, -1), .edge 4 7),
    ((2, 0), .edge 4 8),
    ((-2, 0), .edge 5 8),
    ((-2, 0), .edge 7 8),
    ((0, 2), .side 0 (0, false)),
    ((0, 2), .side 0 (1, false)),
    ((18, -10), .side 1 (0, false)),
    ((-18, 8), .side 2 (0, false)),
    ((-12, -2), .side 2 (1, true)),
    ((0, -4), .side 7 (1, false))]
private theorem c3_1 : certifies data.P data.first 3 1 12 l3_1 := by decide +kernel

private def l4_0 : Cert 16 := [
    ((3, -1), .edge 0 4),
    ((2, 0), .edge 1 3),
    ((1, 1), .edge 1 4),
    ((0, 2), .edge 2 3),
    ((2, 0), .edge 3 5),
    ((-1, 1), .edge 4 7),
    ((-2, 0), .edge 4 8),
    ((2, 0), .edge 5 8),
    ((2, 0), .edge 7 8),
    ((6, -2), .side 0 (0, false)),
    ((6, -2), .side 0 (1, false)),
    ((0, 4), .side 1 (0, false)),
    ((6, -2), .side 2 (0, false)),
    ((6, 2), .side 2 (1, true)),
    ((0, 4), .side 7 (1, false))]
private theorem c4_0 : certifies data.P data.first 4 0 12 l4_0 := by decide +kernel

private def l4_1 : Cert 16 := [
    ((3, 1), .edge 0 4),
    ((-2, 0), .edge 1 3),
    ((-1, -1), .edge 1 4),
    ((0, -2), .edge 2 3),
    ((-2, 0), .edge 3 5),
    ((1, -1), .edge 4 7),
    ((2, 0), .edge 4 8),
    ((-2, 0), .edge 5 8),
    ((-2, 0), .edge 7 8),
    ((6, 2), .side 0 (0, false)),
    ((6, 2), .side 0 (1, false)),
    ((0, -4), .side 1 (0, false)),
    ((-6, 2), .side 2 (0, false)),
    ((-6, -2), .side 2 (1, true)),
    ((0, -4), .side 7 (1, false))]
private theorem c4_1 : certifies data.P data.first 4 1 12 l4_1 := by decide +kernel

private def l6_0 : Cert 16 := [
    ((0, 1), .edge 0 4),
    ((-5, 3), .edge 1 3),
    ((2, -1), .edge 1 4),
    ((3, -3), .edge 2 3),
    ((0, 2), .edge 2 6),
    ((-2, 0), .edge 3 5),
    ((3, -1), .edge 3 6),
    ((1, -1), .edge 4 7),
    ((2, 0), .edge 4 8),
    ((-2, 0), .edge 5 8),
    ((-2, 0), .edge 7 8),
    ((0, 2), .side 0 (0, false)),
    ((0, 2), .side 0 (1, false)),
    ((18, -10), .side 1 (0, false)),
    ((-6, 8), .side 2 (0, false)),
    ((0, -2), .side 2 (1, true)),
    ((0, -4), .side 7 (1, false))]
private theorem c6_0 : certifies data.P data.first 6 0 12 l6_0 := by decide +kernel

private def l6_1 : Cert 16 := [
    ((3, 2), .edge 0 4),
    ((-1, 1), .edge 1 3),
    ((1, 0), .edge 1 4),
    ((-3, -3), .edge 2 3),
    ((0, -2), .edge 2 6),
    ((-4, -2), .edge 3 5),
    ((3, 1), .edge 3 6),
    ((-1, -1), .edge 4 7),
    ((4, 2), .edge 4 8),
    ((-4, -2), .edge 5 8),
    ((-4, -2), .edge 7 8),
    ((6, 4), .side 0 (0, false)),
    ((6, 4), .side 0 (1, false)),
    ((6, -2), .side 1 (0, false)),
    ((-12, -2), .side 2 (0, false)),
    ((-18, -4), .side 2 (1, true)),
    ((-12, -8), .side 7 (1, false))]
private theorem c6_1 : certifies data.P data.first 6 1 12 l6_1 := by decide +kernel

private def l7_0 : Cert 16 := [
    ((0, -1), .edge 0 4),
    ((2, 0), .edge 1 3),
    ((1, 1), .edge 1 4),
    ((0, 2), .edge 2 3),
    ((2, 0), .edge 3 5),
    ((2, 1), .edge 4 7),
    ((-2, 0), .edge 4 8),
    ((2, 0), .edge 5 8),
    ((2, 0), .edge 7 8),
    ((0, -2), .side 0 (0, false)),
    ((0, -2), .side 0 (1, false)),
    ((0, 4), .side 1 (0, false)),
    ((6, -2), .side 2 (0, false)),
    ((6, 2), .side 2 (1, true)),
    ((6, 4), .side 7 (1, false))]
private theorem c7_0 : certifies data.P data.first 7 0 6 l7_0 := by decide +kernel

private def l7_1 : Cert 16 := [
    ((1, 0), .side 7 (1, false))]
private theorem c7_1 : certifies data.P data.first 7 1 1 l7_1 := by decide +kernel

private def l8_0 : Cert 16 := [
    ((3, 0), .edge 0 4),
    ((3, -1), .edge 1 3),
    ((0, 1), .edge 1 4),
    ((-3, 3), .edge 2 3),
    ((3, -1), .edge 3 5),
    ((0, 2), .edge 4 8),
    ((3, -1), .edge 5 8),
    ((6, 0), .side 0 (0, false)),
    ((6, 0), .side 0 (1, false)),
    ((-6, 6), .side 1 (0, false)),
    ((12, -6), .side 2 (0, false)),
    ((6, 0), .side 2 (1, true))]
private theorem c8_0 : certifies data.P data.first 8 0 12 l8_0 := by decide +kernel

private def l8_1 : Cert 16 := [
    ((0, -1), .edge 0 4),
    ((-1, 1), .edge 1 3),
    ((1, 0), .edge 1 4),
    ((3, -1), .edge 2 3),
    ((-1, 1), .edge 3 5),
    ((2, 0), .edge 4 7),
    ((-2, 0), .edge 4 8),
    ((-1, 1), .edge 5 8),
    ((2, 2), .edge 7 8),
    ((0, -2), .side 0 (0, false)),
    ((0, -2), .side 0 (1, false)),
    ((6, -2), .side 1 (0, false)),
    ((-6, 4), .side 2 (0, false)),
    ((0, 2), .side 2 (1, true)),
    ((12, 4), .side 7 (1, false))]
private theorem c8_1 : certifies data.P data.first 8 1 12 l8_1 := by decide +kernel

private def l9_0 : Cert 16 := [
    ((0, 1), .edge 0 4),
    ((-5, 3), .edge 1 3),
    ((2, -1), .edge 1 4),
    ((3, -3), .edge 2 3),
    ((3, -1), .edge 2 6),
    ((-2, 0), .edge 3 5),
    ((3, -1), .edge 3 6),
    ((1, -1), .edge 4 7),
    ((2, 0), .edge 4 8),
    ((-2, 0), .edge 5 8),
    ((-3, 3), .edge 6 9),
    ((-2, 0), .edge 7 8),
    ((0, 2), .side 0 (0, false)),
    ((0, 2), .side 0 (1, false)),
    ((18, -10), .side 1 (0, false)),
    ((-12, 8), .side 2 (0, false)),
    ((-12, 4), .side 2 (1, true)),
    ((0, -4), .side 7 (1, false)),
    ((12, -6), .side 9 (1, true))]
private theorem c9_0 : certifies data.P data.first 9 0 6 l9_0 := by decide +kernel

private def l9_1 : Cert 16 := [
    ((-1, 0), .side 9 (1, true))]
private theorem c9_1 : certifies data.P data.first 9 1 1 l9_1 := by decide +kernel

private def l10_0 : Cert 16 := [
    ((0, -1), .edge 0 4),
    ((5, -1), .edge 1 3),
    ((1, 2), .edge 1 4),
    ((-3, 5), .edge 2 3),
    ((5, -1), .edge 3 5),
    ((2, 2), .edge 4 7),
    ((-2, 0), .edge 4 8),
    ((5, -1), .edge 5 8),
    ((2, 0), .edge 7 8),
    ((0, 2), .edge 7 10),
    ((3, -1), .edge 8 10),
    ((0, -2), .side 0 (0, false)),
    ((0, -2), .side 0 (1, false)),
    ((-6, 10), .side 1 (0, false)),
    ((18, -8), .side 2 (0, false)),
    ((12, 2), .side 2 (1, true)),
    ((12, 4), .side 7 (1, false))]
private theorem c10_0 : certifies data.P data.first 10 0 12 l10_0 := by decide +kernel

private def l10_1 : Cert 16 := [
    ((-3, -2), .edge 0 4),
    ((1, 1), .edge 1 3),
    ((2, 1), .edge 1 4),
    ((3, 1), .edge 2 3),
    ((1, 1), .edge 3 5),
    ((4, 2), .edge 4 7),
    ((-4, -2), .edge 4 8),
    ((1, 1), .edge 5 8),
    ((4, 2), .edge 7 8),
    ((0, 2), .edge 7 10),
    ((-3, -1), .edge 8 10),
    ((-6, -4), .side 0 (0, false)),
    ((-6, -4), .side 0 (1, false)),
    ((6, 2), .side 1 (0, false)),
    ((0, 2), .side 2 (0, false)),
    ((6, 4), .side 2 (1, true)),
    ((24, 8), .side 7 (1, false))]
private theorem c10_1 : certifies data.P data.first 10 1 12 l10_1 := by decide +kernel

private def l11_0 : Cert 16 := [
    ((0, -1), .edge 0 4),
    ((-13, 7), .edge 1 3),
    ((4, -3), .edge 1 4),
    ((9, -5), .edge 2 3),
    ((6, -4), .edge 2 6),
    ((-1, 1), .edge 3 5),
    ((6, -4), .edge 3 6),
    ((5, -3), .edge 4 7),
    ((-2, 0), .edge 4 8),
    ((-1, 1), .edge 5 8),
    ((-12, 6), .edge 6 9),
    ((-4, 2), .edge 7 8),
    ((3, -3), .edge 8 11),
    ((3, -3), .edge 9 12),
    ((-6, 0), .edge 11 14),
    ((3, -3), .edge 12 14),
    ((0, -2), .side 0 (0, false)),
    ((0, -2), .side 0 (1, false)),
    ((42, -26), .side 1 (0, false)),
    ((-30, 16), .side 2 (0, false)),
    ((-24, 14), .side 2 (1, true)),
    ((12, -8), .side 7 (1, false)),
    ((36, -24), .side 9 (1, true)),
    ((0, -12), .side 14 (0, true))]
private theorem c11_0 : certifies data.P data.first 11 0 12 l11_0 := by decide +kernel

private def l11_1 : Cert 16 := [
    ((3, 0), .edge 0 4),
    ((15, -7), .edge 1 3),
    ((-3, 4), .edge 1 4),
    ((-9, 7), .edge 2 3),
    ((-6, 4), .edge 2 6),
    ((3, -1), .edge 3 5),
    ((-6, 4), .edge 3 6),
    ((-3, 3), .edge 4 7),
    ((0, 2), .edge 4 8),
    ((3, -1), .edge 5 8),
    ((12, -6), .edge 6 9),
    ((6, 0), .edge 7 8),
    ((3, 3), .edge 8 11),
    ((-3, 3), .edge 9 12),
    ((6, 0), .edge 11 14),
    ((-3, 3), .edge 12 14),
    ((6, 0), .side 0 (0, false)),
    ((6, 0), .side 0 (1, false)),
    ((-42, 30), .side 1 (0, false)),
    ((36, -18), .side 2 (0, false)),
    ((30, -12), .side 2 (1, true)),
    ((0, 12), .side 7 (1, false)),
    ((-36, 24), .side 9 (1, true)),
    ((0, 12), .side 14 (0, true))]
private theorem c11_1 : certifies data.P data.first 11 1 12 l11_1 := by decide +kernel

private def l12_0 : Cert 16 := [
    ((3, 1), .edge 0 4),
    ((-8, 6), .edge 1 3),
    ((5, -1), .edge 1 4),
    ((6, -4), .edge 2 3),
    ((6, -2), .edge 2 6),
    ((-2, 0), .edge 3 5),
    ((6, -2), .edge 3 6),
    ((4, -2), .edge 4 7),
    ((2, 2), .edge 4 8),
    ((-2, 0), .edge 5 8),
    ((-6, 6), .edge 6 9),
    ((-2, 2), .edge 7 8),
    ((6, 0), .edge 8 11),
    ((6, 0), .edge 9 12),
    ((0, 2), .edge 11 12),
    ((0, 2), .edge 11 14),
    ((3, -1), .edge 12 14),
    ((6, 2), .side 0 (0, false)),
    ((6, 2), .side 0 (1, false)),
    ((36, -16), .side 1 (0, false)),
    ((-18, 14), .side 2 (0, false)),
    ((-18, 10), .side 2 (1, true)),
    ((12, -4), .side 7 (1, false)),
    ((36, -12), .side 9 (1, true)),
    ((12, 0), .side 14 (0, true))]
private theorem c12_0 : certifies data.P data.first 12 0 12 l12_0 := by decide +kernel

private def l12_1 : Cert 16 := [
    ((3, -1), .edge 0 4),
    ((2, 0), .edge 1 3),
    ((1, 1), .edge 1 4),
    ((0, 2), .edge 2 3),
    ((2, 0), .edge 3 5),
    ((2, 0), .edge 4 7),
    ((-2, 2), .edge 4 8),
    ((2, 0), .edge 5 8),
    ((2, 2), .edge 7 8),
    ((6, 0), .edge 8 11),
    ((0, 2), .edge 11 12),
    ((0, 2), .edge 11 14),
    ((3, -1), .edge 12 14),
    ((6, -2), .side 0 (0, false)),
    ((6, -2), .side 0 (1, false)),
    ((0, 4), .side 1 (0, false)),
    ((6, -2), .side 2 (0, false)),
    ((6, 2), .side 2 (1, true)),
    ((12, 4), .side 7 (1, false)),
    ((12, 0), .side 14 (0, true))]
private theorem c12_1 : certifies data.P data.first 12 1 12 l12_1 := by decide +kernel

private def l13_0 : Cert 16 := [
    ((-1, 0), .side 13 (0, true))]
private theorem c13_0 : certifies data.P data.first 13 0 1 l13_0 := by decide +kernel

private def l13_1 : Cert 16 := [
    ((-3, -1), .edge 1 3),
    ((-3, -2), .edge 1 4),
    ((-3, -3), .edge 2 3),
    ((-3, -1), .edge 3 5),
    ((-3, -2), .edge 4 7),
    ((-3, -1), .edge 5 8),
    ((-3, -1), .edge 7 10),
    ((-3, -1), .edge 8 10),
    ((-3, -3), .edge 10 13),
    ((-6, -6), .side 1 (0, false)),
    ((-6, 0), .side 2 (0, false)),
    ((-12, -6), .side 2 (1, true)),
    ((-6, -6), .side 7 (1, false)),
    ((-12, -6), .side 13 (0, true))]
private theorem c13_1 : certifies data.P data.first 13 1 6 l13_1 := by decide +kernel

private def l14_0 : Cert 16 := [
    ((-1, 0), .side 14 (0, true))]
private theorem c14_0 : certifies data.P data.first 14 0 1 l14_0 := by decide +kernel

private def l14_1 : Cert 16 := [
    ((0, -1), .edge 0 4),
    ((5, -3), .edge 1 3),
    ((-2, 1), .edge 1 4),
    ((-3, 3), .edge 2 3),
    ((-3, 1), .edge 2 6),
    ((2, 0), .edge 3 5),
    ((-3, 1), .edge 3 6),
    ((-1, 1), .edge 4 7),
    ((-2, 0), .edge 4 8),
    ((2, 0), .edge 5 8),
    ((3, -3), .edge 6 9),
    ((2, 0), .edge 7 8),
    ((-3, 0), .edge 9 12),
    ((-3, 0), .edge 12 14),
    ((0, -2), .side 0 (0, false)),
    ((0, -2), .side 0 (1, false)),
    ((-18, 10), .side 1 (0, false)),
    ((12, -8), .side 2 (0, false)),
    ((12, -4), .side 2 (1, true)),
    ((0, 4), .side 7 (1, false)),
    ((-18, 6), .side 9 (1, true)),
    ((-6, 0), .side 14 (0, true))]
private theorem c14_1 : certifies data.P data.first 14 1 6 l14_1 := by decide +kernel

private def l15_0 : Cert 16 := [
    ((-1, 0), .side 15 (0, true))]
private theorem c15_0 : certifies data.P data.first 15 0 1 l15_0 := by decide +kernel

private def l15_1 : Cert 16 := [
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
    ((6, 0), .side 15 (0, true))]
private theorem c15_1 : certifies data.P data.first 15 1 6 l15_1 := by decide +kernel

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
  · exact plane_zero (certifies_sound c7_0 h) (certifies_sound c7_1 h)
  · exact plane_zero (certifies_sound c8_0 h) (certifies_sound c8_1 h)
  · exact plane_zero (certifies_sound c9_0 h) (certifies_sound c9_1 h)
  · exact plane_zero (certifies_sound c10_0 h) (certifies_sound c10_1 h)
  · exact plane_zero (certifies_sound c11_0 h) (certifies_sound c11_1 h)
  · exact plane_zero (certifies_sound c12_0 h) (certifies_sound c12_1 h)
  · exact plane_zero (certifies_sound c13_0 h) (certifies_sound c13_1 h)
  · exact plane_zero (certifies_sound c14_0 h) (certifies_sound c14_1 h)
  · exact plane_zero (certifies_sound c15_0 h) (certifies_sound c15_1 h)

end Separation.Fourth.Example16
