import Jammed.AlphabetClear

/-! # Distinct sites in the checkerboard frame -/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset

private def axis (w : Bool) (i : ℕ) : ℕ := if w then 2*i else 2*i+1

private theorem coordinates (s : Socket) :
    2*(origin s).1 = axis s.1 s.2.1 * W ∧ 2*(origin s).2 = axis s.1 s.2.2 * W := by
  rcases s with ⟨w,i,j⟩
  cases w <;> constructor <;> norm_num [axis,origin,loc,atTile,P,shift,hub,point,xy,ev,W_eq] <;>
    ring

private theorem diagonal {a b c d : ℕ} {x y : ℝ}
    (hx : 2*x = (a:ℝ)*W-b*W) (hy : 2*y = (c:ℝ)*W-d*W)
    (h : a+c+2 ≤ b+d ∨ b+d+2 ≤ a+c ∨ a+d+2 ≤ b+c ∨ b+c+2 ≤ a+d) :
    72 < x^2+y^2 := by
  have hW : 0 < W := lt_trans (by norm_num) W_gt
  have gap {i j : ℕ} (ht : i+2 ≤ j) : (i:ℝ)*W+24 < j*W := by
    have hl : (i:ℝ)+2 ≤ j := by exact_mod_cast ht
    linarith only [W_gt,mul_le_mul_of_nonneg_right hl hW.le]
  have sq {z : ℝ} (hz : 12 < z) : (12:ℝ)^2 < z^2 :=
    pow_lt_pow_left₀ hz (by norm_num) (by decide)
  rcases h with h | h | h | h <;> have hh := gap h <;> push_cast at hh
  · linarith only [sq (show 12 < -x-y by linarith only [hx,hy,hh]),sq_nonneg (x-y)]
  · linarith only [sq (show 12 < x+y by linarith only [hx,hy,hh]),sq_nonneg (x-y)]
  · linarith only [sq (show 12 < -x+y by linarith only [hx,hy,hh]),sq_nonneg (x+y)]
  · linarith only [sq (show 12 < x-y by linarith only [hx,hy,hh]),sq_nonneg (x+y)]

/-- Equal flags give a separation of at least one tile side. With
different flags both coordinates differ by at least half a side. -/
theorem socket_gap {s t : Socket} (h : s ≠ t) : 72 < dist2 (origin s) (origin t) := by
  obtain ⟨hs,hs'⟩ := coordinates s
  obtain ⟨ht,ht'⟩ := coordinates t
  apply diagonal (a := axis s.1 s.2.1) (b := axis t.1 t.2.1)
    (c := axis s.1 s.2.2) (d := axis t.1 t.2.2)
  · rw [mul_sub,hs,ht]
  · rw [mul_sub,hs',ht']
  rcases s with ⟨w,i,j⟩
  rcases t with ⟨u,k,l⟩
  cases w <;> cases u <;> simp [axis] at * <;> omega

theorem free_sites {m : ℕ} {U : Finset Node} (hU : U ⊆ rect m m)
    (f : Policy) : Sites (packing m (required m U) f)
      (fun i : Fin (free m U).card => origin ((free m U).equivFin.symm i).val) := by
  have hl (s : ↥(free m U)) : Legal m s.val := all_legal hU s.val (mem_union_right _ s.property)
  constructor
  · exact fun _ hp _ hq => packing_sep hp hq
  · exact fun i => rim_in_packing (hl _) _ _
  · intro i p hp
    exact vacant_clear (fun h => disjoint_left.mp (no_overlap m U) h
      ((free m U).equivFin.symm i).property) (hl _) hp
  · intro i j h
    exact socket_gap (fun he => h ((free m U).equivFin.symm.injective (Subtype.ext he)))

end Jammed.Plane.Alphabet
