import Jammed.ExpandedRims
import Jammed.ExpandedTips

/-! # Distance estimates for full wheels, including cross-cavity pairs -/

noncomputable section
namespace Jammed.Plane.Expanded
open Angular

private theorem lower_sq {a x : ℝ} (h : a ≤ |x|) (ha : 0 ≤ a) : a^2 ≤ x^2 := by
  simpa only [sq_abs] using pow_le_pow_left₀ ha h 2

private theorem away {a b x y z : ℝ} (hx : a ≤ |x-y|) (hz : |z| ≤ b)
    (h : b ≤ a) : (a-b)^2 ≤ (x-(y+z))^2 := by
  apply lower_sq _ (sub_nonneg.mpr h)
  rw [le_abs] at hx ⊢
  rw [abs_le] at hz
  rcases hx with hh|hh
  · left; linarith only [hh,hz]
  · right; linarith only [hh,hz]

private theorem band_dist {x y u v t s : ℝ} (hx : halfSide ≤ |x-u|) (hy : 1/2 ≤ |y-v|)
    (ht : |t| ≤ 1) (hz : |s| ≤ 0 ∨ |t| ≤ r/2) :
    1 ≤ (x-(u+t))^2+(y-(v+s))^2 := by
  unfold halfSide H at hx
  rcases hz with he | he
  · have a := away hx ht (by linarith only [r_pos])
    have b := away hy he (by norm_num)
    linarith only [a,b,r_sq]
  · have a := away hx he (by linarith)
    linarith only [a,sq_nonneg (y-(v+s))]

private theorem patch_dist {x y u v t s : ℝ} (hx : corner ≤ |x-u|) (hy : corner ≤ |y-v|)
    (hz : (|t| ≤ 1 ∧ |s| ≤ 0) ∨ (|t| ≤ 0 ∧ |s| ≤ 1) ∨
       (|t| ≤ r/2 ∧ |s| ≤ 1/2) ∨ (|t| ≤ 1/2 ∧ |s| ≤ r/2)) :
    1 ≤ (x-(u+t))^2+(y-(v+s))^2 := by
  unfold corner at hx hy
  rcases hz with t|t|t|t <;>
    have a := away hx t.1 (by linarith only [r_lo]) <;>
    have b := away hy t.2 (by linarith only [r_lo]) <;>
    linarith only [a,b,r_sq,r_lo]

namespace Sheet
open Line
variable {d : Sheet} {m p : ℕ} {i j k l : ℤ} {x : Pt} {b c : ℕ}

theorem Valid.tip_frame (h : d.Valid m p) (hx : d.Frame x) (i j : ℤ) (hb : b ≤ 12) :
    1 ≤ dist2 x (d.C i j + tipPoint b) := by
  have ab {u : ℝ} (h₁ : d.B u) (i : ℤ) : halfSide ≤ |u - d.c i| := by
    obtain ⟨k,hk⟩ := h₁
    exact centre_gap h (row_inside h middle hk) i
  have ap {u : ℝ} (h₁ : d.P u) (i : ℤ) : corner ≤ |u - d.c i| := by
    obtain ⟨k,hk⟩ := h₁
    exact centre_gap h (row_inside h corners hk) i
  have ad {u : ℝ} (h₁ : d.D u) (i : ℤ) : 1/2 ≤ |u - d.c i| := by
    obtain ⟨k,hk⟩ := ends_iff.mp h₁
    exact centre_gap h (ends_half h hk) i
  have ⟨a,e,t⟩ := offsets hb
  simp only [dist2,C,Prod.fst_add,Prod.snd_add]
  rcases hx with hx|hx|hx
  · apply band_dist (ab hx.1 i) (ad hx.2 j) a
    rcases t with q|q|q|q
    · exact .inl q.2
    · exact .inr (by linarith only [q.1,r_lo])
    · exact .inr q.1
    · exact .inr (by linarith only [q.1,r_lo])
  · rw [add_comm]
    apply band_dist (ab hx.2 j) (ad hx.1 i) e
    rcases t with q|q|q|q
    · exact .inr (by linarith only [q.2,r_lo])
    · exact .inl q.1
    · exact .inr (by linarith only [q.2,r_lo])
    · exact .inr q.2
  · exact patch_dist (ap hx.1 i) (ap hx.2 j) t

theorem Valid.tip_far (h : d.Valid m p) (hd : i ≠ k ∨ j ≠ l) (hb : b ≤ 12) :
    H ≤ dist2 (d.C i j) (d.C k l + tipPoint b) := by
  obtain ⟨a,e,_⟩ := offsets hb
  have hh : H ≤ (H-1)^2 := by unfold H; linarith only [r_sq,r_pos]
  simp only [dist2,C,Prod.fst_add,Prod.snd_add]
  rcases h.split hd with g|g
  · exact hh.trans ((away g a (by linarith only [H3])).trans
      (le_add_of_nonneg_right (sq_nonneg _)))
  · exact hh.trans ((away g e (by linarith only [H3])).trans
      (le_add_of_nonneg_left (sq_nonneg _)))

theorem Valid.tip_other (h : d.Valid m p) (hd : i ≠ k ∨ j ≠ l) (hb : b ≤ 12) (hc : c ≤ 12) :
    1 ≤ dist2 (d.C i j+tipPoint b) (d.C k l+tipPoint c) := by
  have sqr {x y t z : ℝ} (hd : H ≤ |x-y|) (ht : |t| ≤ 1) (hz : |z| ≤ 1) :
      1 ≤ ((x+t)-(y+z))^2 := by
    have hh : 1 ≤ |(x+t)-(y+z)| := by
      rw [le_abs] at hd ⊢
      rw [abs_le] at ht hz
      rcases hd with a|a
      · left; linarith only [a,ht,hz,H3]
      · right; linarith only [a,ht,hz,H3]
    simpa using lower_sq hh zero_le_one
  obtain ⟨a,e,_⟩ := offsets hb
  obtain ⟨a',e',_⟩ := offsets hc
  simp only [dist2,C,Prod.fst_add,Prod.snd_add]
  rcases h.split hd with g|g
  · exact (sqr g a a').trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (sqr g e e').trans (le_add_of_nonneg_left (sq_nonneg _))

end Sheet
end Jammed.Plane.Expanded
