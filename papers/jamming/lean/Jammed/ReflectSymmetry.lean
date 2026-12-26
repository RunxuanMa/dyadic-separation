import Jammed.ReflectAxes
import Jammed.ReflectScalar

/-! # Folding positions by the given reflection symmetries -/

noncomputable section
namespace Jammed.Plane.Reflect
open Refinement Scalar

def inward (t : ℝ) (x : Pt) : Pt := UV (fold t (X x)) (fold t (Y x))

theorem X_inward (t : ℝ) (x : Pt) : X (inward t x) = fold t (X x) := X_UV _ _
theorem Y_inward (t : ℝ) (x : Pt) : Y (inward t x) = fold t (Y x) := Y_UV _ _

variable {t : ℝ} {S : Pt → Prop} {K : Finset Pt} {x : Pt}

private theorem invariant {f : ℝ → Prop} (hn : ∀ z, f (-z) ↔ f z)
    (hp : ∀ z, f (z+4*t) ↔ f z) (a : ℝ) : f (fold t a) ↔ f a := by
  have shift (z : ℝ) (i : ℤ) : f (z+(i:ℝ)*(4*t)) ↔ f z := by
    refine Int.induction_on i (by simp) ?_ ?_
    · intro k ih
      have e : z + (((k:ℤ)+1 : ℤ):ℝ)*(4*t) = z + ((k:ℤ):ℝ)*(4*t) + 4*t := by
        push_cast
        ring
      rw [e, hp]
      exact ih
    · intro k ih
      have he := hp (z + ((-(k:ℤ)-1 : ℤ):ℝ)*(4*t))
      have e : z + ((-(k:ℤ)-1 : ℤ):ℝ)*(4*t) + 4*t = z + ((-(k:ℤ)):ℝ)*(4*t) := by
        push_cast
        ring
      rw [e] at he
      exact he.symm.trans (by simpa only [Int.cast_neg] using ih)
  let i := index t a
  change f (chart t i a) ↔ f a
  unfold chart
  split
  next e =>
    have he : offset t i a = a+((-(i/2):ℤ):ℝ)*(4*t) := by
      have h : (i:ℝ) = 2*((i/2:ℤ):ℝ) := by
        exact_mod_cast (show i = 2*(i/2) by omega)
      unfold offset
      rw [Int.cast_neg]
      linear_combination -2*t * h
    rw [he, shift]
  next e =>
    have he : 2*t - offset t i a = -a + ((i/2+1:ℤ):ℝ)*(4*t) := by
      have h : (i:ℝ) = 2*((i/2:ℤ):ℝ)+1 := by
        exact_mod_cast (show i = 2*(i/2)+1 by omega)
      unfold offset
      rw [Int.cast_add, Int.cast_one]
      linear_combination 2*t * h
    rw [he, shift, hn]

theorem Symmetric.inward_iff (hs : Symmetric t S) (x : Pt) : S (inward t x) ↔ S x := by
  have hx (a b : ℝ) : S (UV (fold t a) b) ↔ S (UV a b) := by
    apply invariant (f := fun z => S (UV z b))
    · intro z
      have e : UV (-z) b = (-(UV z b).2, -(UV z b).1) := by
        apply Prod.ext <;> simp only [UV] <;> ring
      rw [e]
      exact (hs.neg ((UV z b).2,(UV z b).1)).trans (hs.swap _)
    · intro z
      have e : UV (z+4*t) b = ((UV z b).1+2*t, (UV z b).2+2*t) := by
        apply Prod.ext <;> simp only [UV] <;> ring
      rw [e]
      exact hs.plus _
  have hy (a b : ℝ) : S (UV a (fold t b)) ↔ S (UV a b) := by
    apply invariant (f := fun z => S (UV a z))
    · intro z
      have e : UV a (-z) = ((UV a z).2,(UV a z).1) := by
        apply Prod.ext <;> simp only [UV] <;> ring
      rw [e]
      exact hs.swap _
    · intro z
      have e : UV a (z+4*t) = ((UV a z).1+2*t, (UV a z).2-2*t) := by
        apply Prod.ext <;> simp only [UV] <;> ring
      rw [e]
      exact hs.minus _
  rw [inward, hx, hy, UV_axes]

theorem inward_box (ht : 0 < t) (x : Pt) : BoxUV t (inward t x) := by
  change (0 ≤ X (inward t x) ∧ X (inward t x) ≤ 2*t) ∧
    (0 ≤ Y (inward t x) ∧ Y (inward t x) ≤ 2*t)
  rw [X_inward, Y_inward]
  exact ⟨fold_bounds ht _, fold_bounds ht _⟩

theorem inward_id (ht : 0 < t) (h : BoxUV t x) : inward t x = x := by
  unfold inward
  rw [fold_id ht (a := X x) h.1, fold_id ht (a := Y x) h.2, UV_axes]

theorem Cut.image (hk : Cut t S K) (ht : 0 < t) (hs : Symmetric t S) (h : S x) :
    inward t x ∈ K :=
  (hk _).mpr ⟨(hs.inward_iff _).mpr h, inward_box ht _⟩

end Jammed.Plane.Reflect
