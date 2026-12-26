import Envelope

/-! Integer levels and their last crossing indices on the lifted line. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset
variable {j : ℕ}

structure Stairs (j : ℕ) where
  q : ℤ → ℤ
  mono : Monotone q
  period : ∀ i z : ℤ, q (i+P j*z) = q i+4*z

namespace Stairs
variable (s : Stairs j)

lemma bounds (n : ℤ) : ∃ i l, s.q i ≤ n ∧ n < s.q l := by
  let a := n-s.q 0
  refine ⟨0+P j*(-|a|-1),0+P j*(|a|+1),?_⟩
  rw [s.period,s.period]
  have := le_abs_self a
  have := neg_le_abs a
  unfold a at *; omega

lemma has_cut (n : ℤ) : ∃ c, ∀ i : ℤ, s.q i ≤ n ↔ i ≤ c := by
  obtain ⟨a,b,ha,hb⟩ := s.bounds n
  have hh : ∃ b, ∀ z, s.q z ≤ n → z ≤ b := by
    refine ⟨b,fun z hz => ?_⟩
    exact le_of_not_gt fun h => hb.not_ge ((s.mono h.le).trans hz)
  obtain ⟨c,hc,hu⟩ := Int.exists_greatest_of_bdd hh ⟨a,ha⟩
  exact ⟨c,fun i => ⟨hu i,fun hi => (s.mono hi).trans hc⟩⟩

def cut (n : ℤ) := (s.has_cut n).choose

lemma q_le (n i : ℤ) : s.q i ≤ n ↔ i ≤ s.cut n := (s.has_cut n).choose_spec i

lemma lt_q (n i : ℤ) : n < s.q i ↔ s.cut n < i := lt_iff_lt_of_le_iff_le (s.q_le n i)

lemma below (n : ℤ) : s.q (s.cut n) ≤ n := (s.q_le _ _).mpr le_rfl

lemma above (n : ℤ) : n < s.q (s.cut n+1) := (s.lt_q _ _).mpr (by omega)

lemma cut_mono : Monotone s.cut := by
  intro m n h
  exact (s.q_le n _).mp ((s.below m).trans h)

lemma cut_period (n z : ℤ) : s.cut (n+4*z) = s.cut n+P j*z := by
  have ha : s.cut n+P j*z ≤ s.cut (n+4*z) := by
    rw [← s.q_le,s.period]; linarith [s.below n]
  have hb : s.cut (n+4*z) < s.cut n+1+P j*z := by
    rw [← s.lt_q,s.period]; linarith [s.above n]
  omega

lemma cut_four (n : ℤ) : s.cut (n+4) = s.cut n+P j := by
  simpa using s.cut_period n 1

lemma slab {n i : ℤ} (hl : s.cut n < i) (hu : i ≤ s.cut (n+1)) : s.q i = n+1 := by
  have := (s.lt_q n i).mpr hl
  have := (s.q_le (n+1) i).mpr hu
  omega

end Stairs

end Separation.Square.InfiniteJumps.Grid
