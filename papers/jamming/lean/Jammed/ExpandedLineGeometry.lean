import Jammed.ExpandedLineBase

/-! # The frame keeps unit spacing and clears all cavity centres
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

open Line

variable {d : Sheet} {m p : ℕ} {x y : Pt}

private theorem axis_sq {a u : ℝ} (ha : 0 ≤ a) (hu : a ≤ |u|) :
    a^2 ≤ u^2 := by
  simpa only [sq_abs] using (sq_le_sq₀ ha (abs_nonneg u)).mpr hu

private theorem unit_left (hx : 1 ≤ |x.1-y.1|) : 1 ≤ dist2 x y := by
  unfold dist2
  linarith [axis_sq zero_le_one hx, sq_nonneg (x.2-y.2)]

private theorem unit_right (hx : 1 ≤ |x.2-y.2|) : 1 ≤ dist2 x y := by
  unfold dist2
  linarith [axis_sq zero_le_one hx, sq_nonneg (x.1-y.1)]

private theorem unit_product (hne : x ≠ y)
    (hx : x.1 ≠ y.1 → 1 ≤ |x.1-y.1|) (hy : x.2 ≠ y.2 → 1 ≤ |x.2-y.2|) :
    1 ≤ dist2 x y := by
  by_cases h : x.1 = y.1
  · exact unit_right (hy (fun g => hne (Prod.ext h g)))
  · exact unit_left (hx h)

private theorem unit_mixed (h : d.Valid m p)
    (hx : d.B x.1 ∧ d.D x.2) (hy : d.P y.1 ∧ d.P y.2) : 1 ≤ dist2 x y := by
  have h₁ := axis_sq (by norm_num : (0:ℝ) ≤ 1/2) (bp h hx.1 hy.1)
  have h₂ := axis_sq (by linarith [r_lo] : 0 ≤ r/2) (pd h hy.2 hx.2)
  unfold dist2
  linarith [r_sq]

private theorem unit_swap (h : 1 ≤ dist2 x.swap y.swap) : 1 ≤ dist2 x y := by
  simpa only [dist2, Prod.fst_swap, Prod.snd_swap, add_comm] using h

private theorem unit_reverse (h : 1 ≤ dist2 y x) : 1 ≤ dist2 x y := by
  unfold dist2 at h ⊢
  linarith

/-- No two distinct sites of the infinite frame are closer than one. -/
theorem Valid.separated (h : d.Valid m p) (hx : d.Frame x) (hy : d.Frame y)
    (hne : x ≠ y) : 1 ≤ dist2 x y := by
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy
  · exact unit_product hne (tracks h middle hx.1 hy.1) (end_sep h hx.2 hy.2)
  · exact unit_left (bd h hx.1 hy.1)
  · exact unit_mixed h hx hy
  · exact unit_right (bd h hx.2 hy.2)
  · exact unit_product hne (end_sep h hx.1 hy.1) (tracks h middle hx.2 hy.2)
  · exact unit_swap (unit_mixed h hx.symm hy.symm)
  · exact unit_reverse (unit_mixed h hy hx)
  · exact unit_reverse (unit_swap (unit_mixed h hy.symm hx.symm))
  · exact unit_product hne (tracks h corners hx.1 hy.1) (tracks h corners hx.2 hy.2)

private theorem strip_centre_sq {a u : ℝ} {e : ℕ}
    (h : d.Valid m p) (hs : Strip a e) (hu : Track d a e u) (i : ℤ) :
    a^2 ≤ (u-d.c i)^2 := by
  obtain ⟨k,hk⟩ := hu
  exact axis_sq (zero_le_one.trans hs.margin) (centre_gap h (row_inside h hs hk) i)

private theorem end_centre_sq {u : ℝ} (h : d.Valid m p) (hu : d.D u) (i : ℤ) :
    (1/2:ℝ)^2 ≤ (u-d.c i)^2 := by
  obtain ⟨k,hk⟩ := ends_iff.mp hu
  exact axis_sq (by norm_num) (centre_gap h (ends_half h hk) i)

/-- The sharp common lower bound is the squared circumradius of a regular
unit dodecagon. -/
theorem Valid.far (h : d.Valid m p) (hx : d.Frame x) (i j : ℤ) :
    H ≤ dist2 x (d.C i j) := by
  have hB : H = halfSide^2+(1/2:ℝ)^2 := by
    unfold halfSide H
    linarith [r_sq]
  have hP : H = corner^2+corner^2 := by
    unfold corner H
    linarith [r_sq]
  change H ≤ (x.1 - d.c i)^2 + (x.2 - d.c j)^2
  rcases hx with hx|hx|hx
  · rw [hB]
    exact add_le_add (strip_centre_sq h middle hx.1 i) (end_centre_sq h hx.2 j)
  · rw [hB, add_comm (halfSide^2)]
    exact add_le_add (end_centre_sq h hx.1 i) (strip_centre_sq h middle hx.2 j)
  · rw [hP]
    exact add_le_add (strip_centre_sq h corners hx.1 i) (strip_centre_sq h corners hx.2 j)

theorem Valid.offWall (h : d.Valid m p) (hx : d.Frame x) :
    x.1 = x.2 ∨ 1 ≤ |x.1-x.2| := by
  rcases hx with hx|hx|hx
  · exact .inr (bd h hx.1 hx.2)
  · exact .inr (by rw [abs_sub_comm]; exact bd h hx.2 hx.1)
  · exact or_iff_not_imp_left.mpr (tracks h corners hx.1 hx.2)

end Jammed.Plane.Expanded.Sheet
