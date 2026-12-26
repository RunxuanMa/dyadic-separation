import RowSample

/-! Strict improvement forces a nonzero normalization, even for vanishingly small slack. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}

lemma WellSpaced.bridge_X (h : WellSpaced s) {x : ℤ}
    (hl : s.cut (-1)+10*tick j ≤ x) (hu : x < s.cut (-1)+10*tick j+margin j) :
    Interior s (tick j) (x+X j) ∧ s.q (x+X j) = 1 := by
  have ha := h.gap (-1); have hb := h.gap 0
  norm_num at ha hb
  have := h.wid; have := h.many; have := diag_step j
  unfold margin at hu
  have hh : s.cut 0 + tick j < x+X j ∧ x+X j+tick j ≤ s.cut 1 := by omega
  exact ⟨Interior.of_edges (n := 1) (by omega) hh.1 hh.2,s.slab (n := 0) (by omega) (by norm_num; omega)⟩

lemma remMass_long (p : Params j) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (i : ℤ) :
    longWin p f i = remMass p f b s (i+X j)-remMass p f b s i +
      ((s.q (i+X j):ℝ)-s.q i-1)*p.A := by
  unfold longWin inc remMass primitive low; rw [Int.cast_add]; ring

namespace Scale
variable (h : Scale p B f b s D)
include h
lemma hit_bound {i : ℤ} (hi : Hit s i) :
    |win p f (Y j*i)| ≤ 2*D ∧ |longWin p f (Y j*i)| ≤ 2*D := by
  obtain ⟨x,z,hz,hl,hu⟩ := hi
  obtain ⟨ha,he,hb,hf⟩ := h.spaced.bridge 0 x hl hu
  obtain ⟨hc,hg⟩ := h.spaced.bridge_X hl hu
  have h₁ := abs_le.mp (h.control.2 _ ha)
  have h₂ := abs_le.mp (h.control.2 _ hb)
  have h₃ := abs_le.mp (h.control.2 _ hc)
  have hh : P j ∣ Y j*i-x := ⟨z,by linarith⟩
  rw [h.chall.per.win p _ _ hh,h.chall.per.longWin p _ _ hh,remMass_window p f b s x,
    remMass_long p f b s x,he,hf,hg,abs_le,abs_le]
  norm_num; constructor <;> constructor <;> linarith

lemma positive {J : ℤ} (hs : Samples j J) (hj : J ≤ tick j) : 0 < D := by
  by_contra! hz
  obtain ⟨i,hl,hu,_,hi⟩ := hs s h.spaced (s.cut 0-10*tick j)
  have ha := h.spaced.gap (-1)
  norm_num at ha
  have ht := h.spaced.many
  have hb (l : ℤ) (hx : i ≤ l ∧ l ≤ i+1) : Interior s (tick j) l ∧ s.q l = 0 := by
    refine ⟨Interior.of_edges (n := 0) (by omega) ?_ (by omega),s.on_level ?_ (by omega)⟩ <;>
      norm_num <;> omega
  obtain ⟨h₁,h₂⟩ := hb i (by omega)
  obtain ⟨h₃,h₄⟩ := hb (i+1) (by omega)
  have hd : density p f i = 0 := by
    rw [remMass_step p f b s,h₂,h₄]
    linarith [abs_le.mp (h.control.2 _ h₁),abs_le.mp (h.control.2 _ h₃)]
  have hw : win p f (Y j*i) = 0 := by linarith [abs_le.mp (h.hit_bound hi).1]
  have hh := h.chall.oblique i
  simp only [losses,penalty,hd,hw,mul_zero,zero_mul,lt_self_iff_false] at hh
end Scale

theorem positive_eventually : ∀ᶠ j in atTop,
    ∀ (p : Params j) (B : ℝ) (f : ℤ → ℝ) (b : ℝ) (s : Stairs j) (D : ℝ),
    Scale p B f b s D → 0 < D := by
  obtain ⟨J,_,h⟩ := samples_exist
  filter_upwards [h,grid_grows_int (1000*J)] with j hs hj
  intro p B f b s D hd
  exact hd.positive hs (by unfold tick; omega)

end Separation.Square.InfiniteJumps.Grid
