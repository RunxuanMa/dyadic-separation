import TailPoint

/-! The upper end of every short window is controlled at the normalization scale. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

def spike (p : Params j) (f : ℤ → ℝ) (D : ℝ) (i : ℤ) := deficit (win p f i+6*D)
lemma spike_nn (p : Params j) (f : ℤ → ℝ) (D : ℝ) (i : ℤ) : 0 ≤ spike p f D i := deficit_nn _

lemma WellSpaced.jump_count (h : WellSpaced s) (i : ℤ) :
    s.q (i+Y j) = s.q i ∨ s.q (i+Y j) = s.q i+1 ∨ s.q (i+Y j) = s.q i+2 := by
  have hq := s.mono (show i ≤ i+Y j by linarith [y_positive h.size])
  by_cases hh : s.q i+1 < s.q (i+Y j)
  · exact Or.inr (Or.inr (h.high_span i hh).1)
  omega

namespace Scale
variable (h : Scale p B f b s D)
include h

lemma left_low (hi : s.cut (s.q i-1)+10*tick j ≤ i) :
    -3*D ≤ remMass p f b s i := by
  obtain ⟨ha,he⟩ := h.spaced.left_core (s.q i)
  linarith [h.drop hi (h.spaced.fit he) he,(abs_le.mp (h.control.2 _ ha)).1]

lemma right_low (hi : i ≤ s.cut (s.q i)-10*tick j) :
    remMass p f b s i ≤ 3*D := by
  obtain ⟨ha,he⟩ := h.spaced.some_core (s.q i)
  linarith [h.drop hi (h.spaced.fit he.symm) he.symm,(abs_le.mp (h.control.2 _ ha)).2]

lemma window_range (i : ℤ) : -20 ≤ win p f i ∧ win p f i ≤ p.A+6*D := by
  have hx := abs_le.mp (h.cap i)
  have hy := abs_le.mp (h.cap (i+Y j))
  have ha := p.amp
  have hd := h.nn
  rw [remMass_window p f b s i]
  rcases h.spaced.jump_count i with he|he|he
  · rw [he]; constructor <;> linarith
  · rw [he,Int.cast_add,Int.cast_one]
    have hg := h.spaced.gap (s.q i-1)
    rw [sub_add_cancel] at hg
    have := h.spaced.gap (s.q i); have := h.spaced.wid; have := h.spaced.many
    by_cases ht : s.cut (s.q i-1)+10*tick j ≤ i
    · constructor <;> linarith [h.left_low ht]
    have hy' := h.right_low (i := i+Y j) (by rw [he]; omega)
    constructor <;> linarith
  rw [he,Int.cast_add,Int.cast_ofNat]
  obtain ⟨_,hl,hu⟩ := h.spaced.high_span i (by omega)
  have hy' := h.right_low (i := i+Y j) (by rw [he]; exact hu)
  constructor <;> linarith [h.left_low hl]

lemma spike_floor (i : ℤ) :
    -1200*(D+spike p f D i) ≤ losses p f i := by
  obtain ⟨hl,hu⟩ := h.window_range i
  have ha := p.amp
  have ht := theta_range h.chall.size p
  have hd := h.nn
  have hs := spike_nn p f D i
  have hz : -(win p f i+6*D) ≤ spike p f D i := minus_deficit _
  have hb : -200*(D+spike p f D i) ≤ win p f i*(p.A-win p f i) := by
    rcases le_total 0 (win p f i) with hw|hw
    · nlinarith [h.small]
    nlinarith
  unfold losses penalty
  rw [mul_assoc]
  linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ theta p),
    mul_le_mul_of_nonneg_right ht.2 (show 0 ≤ D+spike p f D i by linarith)]
end Scale

end Separation.Square.InfiniteJumps.Grid
