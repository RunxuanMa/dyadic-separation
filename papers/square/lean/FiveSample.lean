import GapForced

/-! Five consecutive irrational translates must meet a plateau interior. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {i l : ℤ}

lemma interior_of_equal {r : ℤ} (hr : 0 ≤ r) (he : s.q (i-r) = s.q (i+r)) :
    Interior s r i := by
  have hl := (s.loc (i-r)).1
  have hu := (s.loc (i+r)).2
  rw [he] at hl
  exact Interior.of_edges hr (by omega) hu

lemma WellSpaced.five (hw : WellSpaced s) (i : ℤ) :
    ∃ r : ℤ, 0 ≤ r ∧ r ≤ 4 ∧ Interior s (2*tick j) (i+r*Y j) := by
  by_contra! hn
  let t := 2*tick j
  have ha := hw.many; have hb := hw.wid; have hc := hw.len
  have hs (r : ℤ) (hl : 0 ≤ r) (hu : r ≤ 4) :
      s.q (i+r*Y j-t) < s.q (i+r*Y j+t) := by
    have ht : 0 ≤ t := by unfold t; omega
    exact lt_of_le_of_ne (s.mono (by omega)) (fun he => hn r hl hu (interior_of_equal ht he))
  have h₀ := hs 0 (by decide) (by decide)
  have h₁ := hs 1 (by decide) (by decide)
  have h₂ := hs 2 (by decide) (by decide)
  have h₃ := hs 3 (by decide) (by decide)
  have h₄ := hs 4 (by decide) (by decide)
  rw [zero_mul,add_zero] at h₀
  rw [one_mul] at h₁
  rw [show i+4*Y j-t=i+overhang j-t+P j by unfold overhang; ring,
    show i+4*Y j+t=i+overhang j+t+P j by unfold overhang; ring,s.turn,s.turn] at h₄
  have ht : t = 2*tick j := rfl
  have hu := hw.over
  have hm := s.mono (show i+t ≤ i+overhang j-t by omega)
  have hm' := s.mono (show i+overhang j+t ≤ i+Y j-t by omega)
  have hx := s.mono (show i+Y j+t ≤ i+2*Y j-t by omega)
  have hy := s.mono (show i+2*Y j+t ≤ i+3*Y j-t by omega)
  have hz := s.mono (show i+3*Y j+t ≤ i-t+P j by omega)
  rw [s.turn] at hz
  omega

lemma Interior.shrink {a r : ℤ} (h : Interior s a i) (hr : r ≤ a) : Interior s r i := by
  unfold Interior at *; omega

lemma WellSpaced.both (hw : WellSpaced s) (h : Interior s (2*tick j) i) (hl : 0 ≤ l)
    (hu : l ≤ 5) : Interior s (tick j) (i+l) ∧ s.q (i+l) = s.q i := by
  have := hw.many
  exact ⟨h.slide (by omega) (by omega),h.level (by omega)⟩

lemma WellSpaced.short_hit (hw : WellSpaced s) (i : ℤ) :
    ∃ m, i ≤ m ∧ m ≤ i+4 ∧ Interior s (2*tick j) (Y j*m) := by
  obtain ⟨a,ha,hu,h⟩ := hw.five (Y j*i)
  exact ⟨i+a,by omega,by omega,by rw [mul_add,mul_comm (Y j) a]; exact h⟩

end Separation.Square.InfiniteJumps.Grid
