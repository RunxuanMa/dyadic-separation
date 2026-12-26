import Separation.Fourth16

/-! # Exact linear subspace and matching terminal vector for the sixteen-site jets -/
noncomputable section
namespace Separation.Fourth.Example16
open Deletion Geometry Distance
open scoped RealInnerProductSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def Z : Data 16 := ![((0, 0), (0, 0)), ((0, 0), (8, 0)), ((0, 0), (0, 0)), ((8, 4), (4, 0)), ((-4, 0), (4, 0)), ((-2, 4), (0, 0)), ((4, 0), (8, 4)), ((-8, 0), (0, 0)), ((-6, 2), (2, -2)), ((8, 0), (0, 0)), ((0, 0), (0, 0)), ((2, -2), (-6, 2)), ((4, 0), (-4, 0)), ((0, 0), (0, 0)), ((0, 0), (-8, 0)), ((0, 0), (0, 0))]
def W : Data 16 := ![((0, 0), (0, 0)), ((0, 0), (54, 20)), ((0, 0), (0, 0)), ((-30, -7), (27, 10)), ((-6, -13), (27, 10)), ((0, 0), (0, 0)), ((-30, -17), (3, -10)), ((-12, -26), (0, 0)), ((6, -6), (-6, 2)), ((-60, -34), (0, 0)), ((-6, -19), (-39, -14)), ((15, -4), (-12, 15)), ((-30, -17), (9, 20)), ((0, 0), (0, 0)), ((0, 0), (18, 40)), ((0, 0), (0, 0))]
def denom : ℤ := 60

def aug : Cert 16 := ((1,0),.side 14 (1,false)) :: data.second
def signCert : Cert 16 := [
    ((3, 1), .edge 0 4),
    ((-6, 6), .edge 1 3),
    ((6, 0), .edge 1 4),
    ((6, -2), .edge 2 3),
    ((6, -2), .edge 2 6),
    ((6, -2), .edge 3 6),
    ((5, -1), .edge 4 7),
    ((2, 2), .edge 4 8),
    ((-6, 6), .edge 6 9),
    ((-2, 2), .edge 7 8),
    ((2, 0), .edge 7 10),
    ((2, 0), .edge 8 10),
    ((6, 0), .edge 8 11),
    ((6, 0), .edge 9 12),
    ((0, 2), .edge 10 13),
    ((0, 2), .edge 11 12),
    ((0, 2), .edge 11 14),
    ((6, -1), .edge 12 14),
    ((3, 0), .edge 12 15),
    ((6, 2), .side 0 (0, false)),
    ((6, 2), .side 0 (1, false)),
    ((36, -12), .side 1 (0, false)),
    ((-12, 12), .side 2 (0, false)),
    ((-12, 12), .side 2 (1, true)),
    ((12, 0), .side 7 (1, false)),
    ((36, -12), .side 9 (1, true)),
    ((6, 2), .side 13 (0, true)),
    ((6, -2), .side 13 (1, false)),
    ((18, 0), .side 14 (0, true)),
    ((6, 0), .side 15 (0, true)),
    ((6, 0), .side 15 (1, true))]
def signK : ℤ := -6
lemma sign_check : cols data.P signCert (pick 14 1 signK) := by decide +kernel
lemma sign_pos : signCert.all (fun q => pos q.1 && raw data.P data.L q.2 &&
  unchanged data.fixed q.2) := by decide +kernel

private def b0_0 : Cert 16 := [
    ((1, 0), .side 0 (0, false))]
private theorem t0_0 : certifies data.P aug 0 0 1 b0_0 := by decide +kernel

private def b0_1 : Cert 16 := [
    ((1, 0), .side 0 (1, false))]
private theorem t0_1 : certifies data.P aug 0 1 1 b0_1 := by decide +kernel

private def b1_0 : Cert 16 := [
    ((1, 0), .side 1 (0, false))]
private theorem t1_0 : certifies data.P aug 1 0 1 b1_0 := by decide +kernel

private def b1_1 : Cert 16 := [
    ((-6, 0), .side 14 (1, false)),
    ((3, -3), .edge 1 3),
    ((-3, 1), .edge 2 3),
    ((-3, 1), .edge 2 6),
    ((-3, 1), .edge 3 6),
    ((3, -3), .edge 6 9),
    ((-3, 0), .edge 9 12),
    ((-3, 0), .edge 12 14),
    ((-12, 6), .side 1 (0, false)),
    ((6, -6), .side 2 (0, false)),
    ((6, -6), .side 2 (1, true)),
    ((-18, 6), .side 9 (1, true)),
    ((-6, 0), .side 14 (0, true))]
private theorem t1_1 : certifies data.P aug 1 1 6 b1_1 := by decide +kernel

private def b2_0 : Cert 16 := [
    ((1, 0), .side 2 (0, false))]
private theorem t2_0 : certifies data.P aug 2 0 1 b2_0 := by decide +kernel

private def b2_1 : Cert 16 := [
    ((-1, 0), .side 2 (1, true))]
private theorem t2_1 : certifies data.P aug 2 1 1 b2_1 := by decide +kernel

private def b3_0 : Cert 16 := [
    ((-12, -6), .side 14 (1, false)),
    ((0, 2), .edge 2 3),
    ((-3, -1), .edge 2 6),
    ((-3, -1), .edge 3 6),
    ((-3, -3), .edge 6 9),
    ((-6, -3), .edge 9 12),
    ((-6, -3), .edge 12 14),
    ((0, -6), .side 2 (0, false)),
    ((6, 0), .side 2 (1, true)),
    ((-18, -6), .side 9 (1, true)),
    ((-12, -6), .side 14 (0, true))]
private theorem t3_0 : certifies data.P aug 3 0 12 b3_0 := by decide +kernel

private def b3_1 : Cert 16 := [
    ((-6, 0), .side 14 (1, false)),
    ((0, -2), .edge 2 3),
    ((-3, 1), .edge 2 6),
    ((-3, 1), .edge 3 6),
    ((3, -3), .edge 6 9),
    ((-3, 0), .edge 9 12),
    ((-3, 0), .edge 12 14),
    ((-6, 0), .side 2 (0, false)),
    ((0, -6), .side 2 (1, true)),
    ((-18, 6), .side 9 (1, true)),
    ((-6, 0), .side 14 (0, true))]
private theorem t3_1 : certifies data.P aug 3 1 12 b3_1 := by decide +kernel

private def b4_0 : Cert 16 := [
    ((6, 0), .side 14 (1, false)),
    ((3, 0), .edge 0 4),
    ((-3, 3), .edge 1 3),
    ((3, 0), .edge 1 4),
    ((3, -1), .edge 2 3),
    ((3, -1), .edge 2 6),
    ((3, -1), .edge 3 6),
    ((-3, 3), .edge 6 9),
    ((3, 0), .edge 9 12),
    ((3, 0), .edge 12 14),
    ((6, 0), .side 0 (0, false)),
    ((6, 0), .side 0 (1, false)),
    ((18, -6), .side 1 (0, false)),
    ((-6, 6), .side 2 (0, false)),
    ((-6, 6), .side 2 (1, true)),
    ((18, -6), .side 9 (1, true)),
    ((6, 0), .side 14 (0, true))]
private theorem t4_0 : certifies data.P aug 4 0 12 b4_0 := by decide +kernel

private def b4_1 : Cert 16 := [
    ((-6, 0), .side 14 (1, false)),
    ((3, 0), .edge 0 4),
    ((3, -3), .edge 1 3),
    ((-3, 0), .edge 1 4),
    ((-3, 1), .edge 2 3),
    ((-3, 1), .edge 2 6),
    ((-3, 1), .edge 3 6),
    ((3, -3), .edge 6 9),
    ((-3, 0), .edge 9 12),
    ((-3, 0), .edge 12 14),
    ((6, 0), .side 0 (0, false)),
    ((6, 0), .side 0 (1, false)),
    ((-18, 6), .side 1 (0, false)),
    ((6, -6), .side 2 (0, false)),
    ((6, -6), .side 2 (1, true)),
    ((-18, 6), .side 9 (1, true)),
    ((-6, 0), .side 14 (0, true))]
private theorem t4_1 : certifies data.P aug 4 1 12 b4_1 := by decide +kernel

private def b6_0 : Cert 16 := [
    ((-2, 0), .side 14 (1, false)),
    ((-1, 1), .edge 2 6),
    ((1, -1), .edge 6 9),
    ((-1, 0), .edge 9 12),
    ((-1, 0), .edge 12 14),
    ((2, 0), .side 2 (0, false)),
    ((4, -2), .side 2 (1, true)),
    ((-6, 2), .side 9 (1, true)),
    ((-2, 0), .side 14 (0, true))]
private theorem t6_0 : certifies data.P aug 6 0 4 b6_0 := by decide +kernel

private def b6_1 : Cert 16 := [
    ((-4, -2), .side 14 (1, false)),
    ((-1, -1), .edge 2 6),
    ((-1, -1), .edge 6 9),
    ((-2, -1), .edge 9 12),
    ((-2, -1), .edge 12 14),
    ((-4, -2), .side 2 (0, false)),
    ((-2, 0), .side 2 (1, true)),
    ((-6, -2), .side 9 (1, true)),
    ((-4, -2), .side 14 (0, true))]
private theorem t6_1 : certifies data.P aug 6 1 4 b6_1 := by decide +kernel

private def b7_0 : Cert 16 := [
    ((6, 0), .side 14 (1, false)),
    ((-3, 3), .edge 1 3),
    ((3, 0), .edge 1 4),
    ((3, -1), .edge 2 3),
    ((3, -1), .edge 2 6),
    ((3, -1), .edge 3 6),
    ((3, 0), .edge 4 7),
    ((-3, 3), .edge 6 9),
    ((3, 0), .edge 9 12),
    ((3, 0), .edge 12 14),
    ((18, -6), .side 1 (0, false)),
    ((-6, 6), .side 2 (0, false)),
    ((-6, 6), .side 2 (1, true)),
    ((6, 0), .side 7 (1, false)),
    ((18, -6), .side 9 (1, true)),
    ((6, 0), .side 14 (0, true))]
private theorem t7_0 : certifies data.P aug 7 0 6 b7_0 := by decide +kernel

private def b7_1 : Cert 16 := [
    ((1, 0), .side 7 (1, false))]
private theorem t7_1 : certifies data.P aug 7 1 1 b7_1 := by decide +kernel

private def b8_0 : Cert 16 := [
    ((18, -6), .side 14 (1, false)),
    ((3, 3), .edge 0 4),
    ((-18, 12), .edge 1 3),
    ((9, -3), .edge 1 4),
    ((12, -6), .edge 2 3),
    ((12, -6), .edge 2 6),
    ((12, -6), .edge 3 6),
    ((6, -4), .edge 4 7),
    ((6, 2), .edge 4 8),
    ((-18, 12), .edge 6 9),
    ((-6, 2), .edge 7 8),
    ((9, -3), .edge 9 12),
    ((9, -3), .edge 12 14),
    ((6, 6), .side 0 (0, false)),
    ((6, 6), .side 0 (1, false)),
    ((72, -36), .side 1 (0, false)),
    ((-36, 24), .side 2 (0, false)),
    ((-36, 24), .side 2 (1, true)),
    ((12, -12), .side 7 (1, false)),
    ((72, -36), .side 9 (1, true)),
    ((18, -6), .side 14 (0, true))]
private theorem t8_0 : certifies data.P aug 8 0 24 b8_0 := by decide +kernel

private def b8_1 : Cert 16 := [
    ((-6, 6), .side 14 (1, false)),
    ((3, -3), .edge 0 4),
    ((12, -6), .edge 1 3),
    ((-3, 3), .edge 1 4),
    ((-6, 4), .edge 2 3),
    ((-6, 4), .edge 2 6),
    ((-6, 4), .edge 3 6),
    ((0, 2), .edge 4 7),
    ((-6, 2), .edge 4 8),
    ((12, -6), .edge 6 9),
    ((6, 2), .edge 7 8),
    ((-3, 3), .edge 9 12),
    ((-3, 3), .edge 12 14),
    ((6, -6), .side 0 (0, false)),
    ((6, -6), .side 0 (1, false)),
    ((-36, 24), .side 1 (0, false)),
    ((24, -12), .side 2 (0, false)),
    ((24, -12), .side 2 (1, true)),
    ((12, 12), .side 7 (1, false)),
    ((-36, 24), .side 9 (1, true)),
    ((-6, 6), .side 14 (0, true))]
private theorem t8_1 : certifies data.P aug 8 1 24 b8_1 := by decide +kernel

private def b9_0 : Cert 16 := [
    ((-2, 0), .side 14 (1, false)),
    ((-1, 0), .edge 9 12),
    ((-1, 0), .edge 12 14),
    ((-2, 0), .side 9 (1, true)),
    ((-2, 0), .side 14 (0, true))]
private theorem t9_0 : certifies data.P aug 9 0 2 b9_0 := by decide +kernel

private def b9_1 : Cert 16 := [
    ((-1, 0), .side 9 (1, true))]
private theorem t9_1 : certifies data.P aug 9 1 1 b9_1 := by decide +kernel

private def b11_0 : Cert 16 := [
    ((-6, 6), .side 14 (1, false)),
    ((3, -3), .edge 0 4),
    ((-12, 6), .edge 1 3),
    ((3, -3), .edge 1 4),
    ((6, -4), .edge 2 3),
    ((6, -4), .edge 2 6),
    ((6, -4), .edge 3 6),
    ((6, -4), .edge 4 7),
    ((-6, 2), .edge 4 8),
    ((-12, 6), .edge 6 9),
    ((-6, 2), .edge 7 8),
    ((6, -6), .edge 8 11),
    ((3, -3), .edge 9 12),
    ((-12, 0), .edge 11 14),
    ((3, -3), .edge 12 14),
    ((6, -6), .side 0 (0, false)),
    ((6, -6), .side 0 (1, false)),
    ((36, -24), .side 1 (0, false)),
    ((-24, 12), .side 2 (0, false)),
    ((-24, 12), .side 2 (1, true)),
    ((12, -12), .side 7 (1, false)),
    ((36, -24), .side 9 (1, true)),
    ((-6, -18), .side 14 (0, true))]
private theorem t11_0 : certifies data.P aug 11 0 24 b11_0 := by decide +kernel

private def b11_1 : Cert 16 := [
    ((18, -6), .side 14 (1, false)),
    ((3, 3), .edge 0 4),
    ((6, 0), .edge 1 3),
    ((3, 3), .edge 1 4),
    ((0, 2), .edge 2 3),
    ((0, 2), .edge 2 6),
    ((0, 2), .edge 3 6),
    ((0, 2), .edge 4 7),
    ((6, 2), .edge 4 8),
    ((6, 0), .edge 6 9),
    ((6, 2), .edge 7 8),
    ((6, 6), .edge 8 11),
    ((3, 3), .edge 9 12),
    ((12, 0), .edge 11 14),
    ((3, 3), .edge 12 14),
    ((6, 6), .side 0 (0, false)),
    ((6, 6), .side 0 (1, false)),
    ((0, 12), .side 1 (0, false)),
    ((12, 0), .side 2 (0, false)),
    ((12, 0), .side 2 (1, true)),
    ((12, 12), .side 7 (1, false)),
    ((0, 12), .side 9 (1, true)),
    ((18, 18), .side 14 (0, true))]
private theorem t11_1 : certifies data.P aug 11 1 24 b11_1 := by decide +kernel

private def b12_0 : Cert 16 := [
    ((-6, 0), .side 14 (1, false)),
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
    ((0, -1), .edge 12 14),
    ((6, 0), .side 0 (0, false)),
    ((6, 0), .side 0 (1, false)),
    ((18, -6), .side 1 (0, false)),
    ((-6, 6), .side 2 (0, false)),
    ((-6, 6), .side 2 (1, true)),
    ((12, 0), .side 7 (1, false)),
    ((18, -6), .side 9 (1, true)),
    ((6, 0), .side 14 (0, true))]
private theorem t12_0 : certifies data.P aug 12 0 12 b12_0 := by decide +kernel

private def b12_1 : Cert 16 := [
    ((6, 0), .side 14 (1, false)),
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
    ((6, -1), .edge 12 14),
    ((6, 0), .side 0 (0, false)),
    ((6, 0), .side 0 (1, false)),
    ((18, -6), .side 1 (0, false)),
    ((-6, 6), .side 2 (0, false)),
    ((-6, 6), .side 2 (1, true)),
    ((12, 0), .side 7 (1, false)),
    ((18, -6), .side 9 (1, true)),
    ((18, 0), .side 14 (0, true))]
private theorem t12_1 : certifies data.P aug 12 1 12 b12_1 := by decide +kernel

private def b14_0 : Cert 16 := [
    ((-1, 0), .side 14 (0, true))]
private theorem t14_0 : certifies data.P aug 14 0 1 b14_0 := by decide +kernel

private def b14_1 : Cert 16 := [
    ((1, 0), .side 14 (1, false))]
private theorem t14_1 : certifies data.P aug 14 1 1 b14_1 := by decide +kernel

private def b15_0 : Cert 16 := [
    ((-1, 0), .side 15 (0, true))]
private theorem t15_0 : certifies data.P aug 15 0 1 b15_0 := by decide +kernel

private def b15_1 : Cert 16 := [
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
private theorem t15_1 : certifies data.P aug 15 1 6 b15_1 := by decide +kernel

def baseSite (i : V) : Prop := i ≠ 5 ∧ i ≠ 10 ∧ i ≠ 13
instance (i : V) : Decidable (baseSite i) := by unfold baseSite;infer_instance

lemma residual_fixed {v : Velocity 16} (h : Vanish data.P v aug)
    {i : V} (hi : baseSite i) : v i = 0 := by
  fin_cases i
  · exact plane_zero (certifies_sound t0_0 h) (certifies_sound t0_1 h)
  · exact plane_zero (certifies_sound t1_0 h) (certifies_sound t1_1 h)
  · exact plane_zero (certifies_sound t2_0 h) (certifies_sound t2_1 h)
  · exact plane_zero (certifies_sound t3_0 h) (certifies_sound t3_1 h)
  · exact plane_zero (certifies_sound t4_0 h) (certifies_sound t4_1 h)
  · exact (by decide : ¬ baseSite 5) hi |>.elim
  · exact plane_zero (certifies_sound t6_0 h) (certifies_sound t6_1 h)
  · exact plane_zero (certifies_sound t7_0 h) (certifies_sound t7_1 h)
  · exact plane_zero (certifies_sound t8_0 h) (certifies_sound t8_1 h)
  · exact plane_zero (certifies_sound t9_0 h) (certifies_sound t9_1 h)
  · exact (by decide : ¬ baseSite 10) hi |>.elim
  · exact plane_zero (certifies_sound t11_0 h) (certifies_sound t11_1 h)
  · exact plane_zero (certifies_sound t12_0 h) (certifies_sound t12_1 h)
  · exact (by decide : ¬ baseSite 13) hi |>.elim
  · exact plane_zero (certifies_sound t14_0 h) (certifies_sound t14_1 h)
  · exact plane_zero (certifies_sound t15_0 h) (certifies_sound t15_1 h)

end Separation.Fourth.Example16
end
