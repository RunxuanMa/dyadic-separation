import Boundary
import RectScore

/-! Exact mixed difference and its sparse two-step correction. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ}

def summand (j : ℕ) (b : ℝ) (m : ℤ) : Kernel4 := fun x a y d =>
  gated j b (x-a) (y-d) * wave j (phase j x y - m)

lemma shift_box (j : ℕ) (b : ℝ) (m u v : ℤ) :
    box j (pull u v (summand j b m)) = frame j b (m + phase j u v) := by
  unfold frame
  congr 1
  funext x a y d
  simp only [pull,summand,sub_sub_sub_cancel_right]
  rw [show phase j (x-u) (y-v) - m = phase j x y - (m + phase j u v) by
    unfold phase; ring]

lemma shift20 (j : ℕ) : phase j 2 0 = X j := by
  rw [hor_step]; unfold phase; ring

lemma shift02 (j : ℕ) : phase j 0 2 = 2 - X j := by
  unfold phase; linarith [transition j,hor_step j]

lemma shift22 (j : ℕ) : phase j 2 2 = 2 := by
  unfold phase; linarith [transition j]

theorem mixed_frame (j : ℕ) (b : ℝ) (m : ℤ) :
    crossOp (deltaLine (W j)) (deltaLine (V j)) (summand j b m) =
    frame j b (m+2) - frame j b (m+X j) - (frame j b (m+(2-X j)) - frame j b m) := by
  rw [cross_delta,shift_box,shift_box,shift_box,shift20,shift02,shift22]
  rfl

def jump2 (j : ℕ) (u : ℤ) := wave j (u-2) - wave j u + 4 * rate j

def correction (j : ℕ) (b : ℝ) (m : ℤ) : Kernel4 := fun x a y d =>
  gated j b (x-a) (y-d) * jump2 j (phase j (x+2) y - m)

lemma correction_eq (j : ℕ) (b : ℝ) (m : ℤ) :
    crossOp (deltaLine (W j)) (linePair (V j)) (correction j b m) =
    frame j b (m+2) - frame j b (m-X j+2) - (frame j b m - frame j b (m-X j)) := by
  have he : correction j b m =
      fun x a y d => (summand j b (m-X j+2) x a y d - summand j b (m-X j) x a y d) -
        (-(gated j b (x-a) (y-d) * (4 * rate j))) := by
    funext x a y d
    simp only [correction,jump2,summand,horizontal]
    rw [show phase j x y + X j - m - 2 = phase j x y - (m-X j+2) by ring,
      show phase j x y + X j - m = phase j x y - (m-X j) by ring]
    ring
  rw [he,horiz_sub,horiz_invariant j (fun x y => -(gated j b x y * (4 * rate j))),
    sub_zero,horiz_sub,cross_horiz,cross_horiz,shift_box,shift_box,shift20,
    show m-X j+2+X j = m+2 by ring,sub_add_cancel]
  rfl

def corner (j : ℕ) (b : ℝ) (m : ℤ) :=
  -crossOp (tgt (W j)) (tgt (V j)) (summand j b m)

def remainder (j : ℕ) (b : ℝ) (m : ℤ) :=
  crossOp (deltaLine (W j)) (linePair (V j)) (correction j b m) -
     crossOp (tgt (W j)) (src (V j)) (summand j b m) -
     crossOp (src (W j)) (tgt (V j)) (summand j b m) -
     crossOp (src (W j)) (src (V j)) (summand j b m)

theorem frame_second (j : ℕ) (b : ℝ) (m : ℤ) :
    frame j b (m+X j) + frame j b (m-X j) - 2 * frame j b m =
      corner j b m + remainder j b m := by
  have h := mixed_frame j b m
  rw [cross_split (by unfold W; omega) (by unfold V; omega),
    show m+(2-X j) = m-X j+2 by ring] at h
  rw [corner,remainder,correction_eq]
  linarith

lemma jump2_cases (hj : 3 ≤ j) (u : ℤ) :
    jump2 j u = 0 ∨ jump2 j u = 1 ∧ (P j/2 ∣ u-1 ∨ P j/2 ∣ u-2) := by
  have hp := (geom_bounds hj).2.2
  have hh : 2 < P j/2 := by omega
  have hz : 0 < P j/2 := by omega
  have h₁ := Int.emod_nonneg (u-1) hz.ne'
  have h₂ := Int.emod_lt_of_pos (u-1) hz
  have h₃ := Int.emod_lt_of_pos (u-2-1) hz
  have h := remainder_step (by decide : (0:ℤ)<2) hh (u-2-1)
  rw [show u-2-1+2=u-1 by ring] at h
  rcases h with h|h
  · left
    have he : tooth (P j/2) (u-2-1) = tooth (P j/2) (u-1) + 4 := by
      unfold tooth; omega
    unfold jump2 wave
    rw [he,Int.cast_add,Int.cast_ofNat]; ring
  · right
    constructor
    · have he : tooth (P j/2) (u-2-1) = tooth (P j/2) (u-1) + 4 - P j := by
        have := twice_half j
        unfold tooth; omega
      unfold jump2 wave
      rw [he,Int.cast_sub,Int.cast_add,Int.cast_ofNat]
      linarith [mul_rate hj]
    · by_cases he : (u-1)%(P j/2) = 0
      · exact .inl (Int.dvd_iff_emod_eq_zero.mpr he)
      right
      refine Int.dvd_iff_emod_eq_zero.mpr ?_
      rw [show u-2 = (u-1)-1 by ring,Int.sub_emod,Int.emod_eq_of_lt
        (by decide : (0:ℤ) ≤ 1) (show 1 < P j/2 by omega)]
      rw [show (u-1)%(P j/2) - 1 = 0 by omega, Int.zero_emod]

end Separation.Square.InfiniteJumps.Grid
