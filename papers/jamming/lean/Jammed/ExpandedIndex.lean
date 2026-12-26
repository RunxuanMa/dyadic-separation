import Jammed.ExpandedLine
import Jammed.ExpandedGraftBase

/-! # Dodecagon centres in the finite cut -/

noncomputable section
namespace Jammed.Plane.Expanded
open Angular

def Cell (m : ℕ) (i j : ℤ) : Prop :=
  0 < i+j ∧ i+j < 2*m ∧ 0 < i-j ∧ i-j < 2*m

def Inner (t : ℝ) (x : Pt) : Prop :=
  1 ≤ x.1+x.2 ∧ x.1+x.2 ≤ 2*t-1 ∧ 1 ≤ x.1-x.2 ∧ x.1-x.2 ≤ 2*t-1

theorem H3 : 3 < H := by unfold H; linarith only [r_lo]

theorem inner_box {x : Pt} {t : ℝ} (h : Inner t x) : Sheet.Box t x := by
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem box_iff {x : Pt} {t : ℝ} : Sheet.Box t x ↔ Refinement.BoxUV t x := by
  simp only [Sheet.Box, Refinement.BoxUV,and_assoc]

namespace Sheet
variable {d : Sheet} {m p : ℕ} {i j k l : ℤ}

theorem Valid.tpos (h : d.Valid m p) : 0 < d.c m := by
  rw [h.top]
  have hm : 0 < (m:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 3) h.size
  exact add_pos_of_pos_of_nonneg (mul_pos hm H_pos) (Nat.cast_nonneg _)

theorem Valid.step (h : d.Valid m p) (hi : i < k) : d.c i + H ≤ d.c k := by
  have hr : d.c (i+1) ≤ d.c k := (Line.ordered h).monotone (by omega)
  rw [h.edge] at hr
  linarith only [hr, Nat.cast_nonneg (α := ℝ) (d.s i)]

theorem Valid.back (h : d.Valid m p) (i : ℤ) : d.c (i-2*m) = d.c i - 2*d.c m := by
  have e := h.shift (i-2*m)
  rw [sub_add_cancel] at e
  linarith only [e]

theorem Valid.across (h : d.Valid m p) (i : ℤ) : d.c (2*m-i) = 2*d.c m - d.c i := by
  rw [show 2*(m:ℤ)-i = -i + 2*m by omega, h.shift, h.odd]
  ring

theorem Valid.split (h : d.Valid m p) (hd : i ≠ k ∨ j ≠ l) :
    H ≤ |d.c i - d.c k| ∨ H ≤ |d.c j - d.c l| := by
  have a {u v : ℤ} (e : u ≠ v) : H ≤ |d.c u - d.c v| := by
    apply le_abs.mpr
    rcases lt_or_gt_of_ne e with g | g
    · right; linarith only [h.step g]
    · left; linarith only [h.step g]
  exact hd.imp a a

theorem Valid.hub_gap (h : d.Valid m p) (hd : i ≠ k ∨ j ≠ l) :
    H^2 ≤ dist2 (d.C i j) (d.C k l) := by
  have e (a b : ℝ) (ha : H ≤ |a|) : H^2 ≤ a^2+b^2 := by
    have ht := pow_le_pow_left₀ H_pos.le ha 2
    rw [sq_abs] at ht
    exact ht.trans (le_add_of_nonneg_right (sq_nonneg _))
  unfold dist2 C
  rcases h.split hd with g | g
  · exact e _ _ g
  · rw [add_comm]; exact e _ _ g

theorem Valid.margin (h : d.Valid m p) (hi : Cell m i j) :
    H ≤ d.c i + d.c j ∧ d.c i + d.c j ≤ 2*d.c m-H ∧
    H ≤ d.c i - d.c j ∧ d.c i - d.c j ≤ 2*d.c m-H := by
  obtain ⟨ll,lh,rl,rh⟩ := hi
  have a := h.step (show -j < i by omega)
  have b := h.step (show i < 2*(m:ℤ)-j by omega)
  have c := h.step (show j < i by omega)
  have e := h.step (show i < j+2*m by omega)
  rw [h.odd] at a
  rw [h.across] at b
  rw [h.shift] at e
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c],by linarith only [e]⟩

theorem Valid.near_inner (h : d.Valid m p) (hi : Cell m i j) {x : Pt}
    (hu : |x.1| ≤ 1) (hv : |x.2| ≤ 1) : Inner (d.c m) (d.C i j+x) := by
  obtain ⟨a,b,c,e⟩ := h.margin hi
  obtain ⟨f,g⟩ := abs_le.mp hu
  obtain ⟨u,v⟩ := abs_le.mp hv
  have hs := H3
  simp only [Inner, C, Prod.fst_add, Prod.snd_add]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem Valid.from_box (h : d.Valid m p) (ho : (i+j)%2 = 1) {x : Pt}
    (hu : |x.1| ≤ 1) (hv : |x.2| ≤ 1) (hb : Box (d.c m) (d.C i j+x)) : Cell m i j := by
  obtain ⟨f,g⟩ := abs_le.mp hu
  obtain ⟨u,v⟩ := abs_le.mp hv
  simp only [Box, C, Prod.fst_add, Prod.snd_add] at hb
  obtain ⟨a,b,c,e⟩ := hb
  have hs := H3
  refine ⟨?_,?_,?_,?_⟩ <;> by_contra hh
  · have hl := h.step (show i < -j by omega)
    rw [h.odd] at hl
    linarith only [a,g,v,hs,hl]
  · have hl := h.step (show 2*(m:ℤ)-j < i by omega)
    rw [h.across] at hl
    linarith only [b,f,u,hs,hl]
  · have hl := h.step (show i < j by omega)
    linarith only [c,g,u,hs,hl]
  · have hl := h.step (show j+2*m < i by omega)
    rw [h.shift] at hl
    linarith only [e,f,v,hs,hl]

end Sheet
end Jammed.Plane.Expanded
