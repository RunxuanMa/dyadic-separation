import Jammed.AngularFrame

/-! # Rim labels from the four strips and two bands -/

noncomputable section
namespace Jammed.Plane.Angular.Frame.Bars

variable {f : Frame} {s : Gaps}

theorem tracks (h : f.Bars s) (hj : f.Joined s) : f.rates.Tracks f.rim := by
  have b (a c : ℤ) := (h.bottom a c).transfer cross_under (h.rows a c (Nat.zero_le _))
  have t (a c : ℤ) := (h.top a c).transfer cross_above (h.rows a c le_rfl)
  have l (a c : ℤ) := (h.left a c).transfer cross_west (h.cols a c (Nat.zero_le _))
  have u (a c : ℤ) := (h.right a c).transfer cross_east (h.cols a c le_rfl)
  intro i j k hk
  interval_cases k
  · have hd : -under = dir 0 := by
      apply Prod.ext <;> norm_num [under, dir]
      ring
    have he := (b i j).2.1.reverse
    rw [hj.p00, hj.x01, hd] at he
    exact he
  · have he := (l i j).2.1
    rw [hj.p00, hj.y10] at he
    exact he
  · have hd : -ex = dir 2 := by apply Prod.ext <;> norm_num [ex, dir]
    have he := (h.ycross i j (Nat.zero_le _)).reverse
    rw [hj.y00, hj.y10, hd] at he
    exact he
  · have hd : -east = dir 3 := by
      apply Prod.ext <;> norm_num [east, dir]
      ring
    have he := (u (i-1) j).2.1.reverse
    rw [hj.p10, hj.y00, sub_add_cancel, hd] at he
    exact he
  · have hd : under-ex = dir 4 := by apply Prod.ext <;> norm_num [under, ex, dir]
    have he := (b (i-1) j).2.2
    rw [hj.p10, hj.x11, sub_add_cancel, hd] at he
    exact he
  · have hd : -ey = dir 5 := by apply Prod.ext <;> norm_num [ey, dir]
    have he := (h.xcross (i-1) j le_rfl).reverse
    rw [hj.x10, hj.x11, sub_add_cancel, hd] at he
    exact he
  · have hd : -(above-ex) = dir 6 := by
      apply Prod.ext <;> norm_num [above, ex, dir]
      ring
    have he := (t (i-1) (j-1)).2.2.reverse
    rw [hj.p11, hj.x10, sub_add_cancel, sub_add_cancel, hd] at he
    exact he
  · have hd : east-ey = dir 7 := by apply Prod.ext <;> norm_num [east, ey, dir]
    have he := (u (i-1) (j-1)).2.2
    rw [hj.p11, hj.y01, sub_add_cancel, sub_add_cancel, hd] at he
    exact he
  · have he := h.ycross i (j-1) le_rfl
    rw [hj.y01, hj.y11, sub_add_cancel] at he
    exact he
  · have hd : -(west-ey) = dir 9 := by
      apply Prod.ext <;> norm_num [west, ey, dir]
      ring
    have he := (l i (j-1)).2.2.reverse
    rw [hj.p01, hj.y11, sub_add_cancel, hd] at he
    exact he
  · have he := (t i (j-1)).2.1
    rw [hj.p01, hj.x00, sub_add_cancel] at he
    exact he
  · have he := h.xcross i j (Nat.zero_le _)
    rw [hj.x00, hj.x01] at he
    exact he

/-- Every patch and band velocity equals the translation on the rim. -/
theorem fixed (h : f.Bars s) (hj : f.Joined s) (hz : f.rates.Flat 0 0)
    (i j : ℤ) (a b : ℕ) :
    (a ≤ s i+1 → b ≤ s j+1 → f.patch i j a b = f.rim 0 0 1) ∧
    (a ≤ s i → b ≤ 1 → f.bandX i j a b = f.rim 0 0 1) ∧
    (a ≤ 1 → b ≤ s j → f.bandY i j a b = f.rim 0 0 1) := by
  have hv {k : ℕ} (hk : k < 12) := (h.tracks hj).constant (h.spans hj) hz i j hk
  obtain ⟨ha,hb,hx,hy⟩ := hz i j
  have hr := h.rows i j (Nat.zero_le _)
  have hc := h.cols i j (Nat.zero_le _)
  rw [ha] at hr
  rw [hb] at hc
  refine ⟨?_, ?_, ?_⟩
  · intro hi hj'
    rw [(h.grid i j).fixed cross_axes hr hc hi hj', hj.p00]
    exact hv (by decide)
  · intro hi hj'
    have he := h.xcross i j hi
    rw [hx] at he
    have hu := ((h.bottom i j).transfer cross_under hr).1
    have ht : f.bandX i j a 1 = f.rim 0 0 1 := by
      rw [hu.fixed hi, hj.x01]
      exact hv (by decide)
    interval_cases b
    · exact he.zero.symm.trans ht
    · exact ht
  · intro hi hj'
    have he := h.ycross i j hj'
    rw [hy] at he
    have hu := ((h.left i j).transfer cross_west hc).1
    have ht : f.bandY i j 1 b = f.rim 0 0 1 := by
      rw [hu.fixed hj', hj.y10]
      exact hv (by decide)
    interval_cases a
    · exact he.zero.symm.trans ht
    · exact ht

end Jammed.Plane.Angular.Frame.Bars
