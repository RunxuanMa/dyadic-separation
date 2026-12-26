import Jammed.ReflectScalar

/-! # The two-step period of the scalar fold -/

noncomputable section
namespace Jammed.Plane.Reflect.Scalar

variable {t : ℝ}

theorem offset_add (t a : ℝ) (i : ℤ) :
    offset t (i+2) (a+4*t) = offset t i a := by
  unfold offset
  push_cast
  ring

theorem index_add (ht : 0 < t) (a : ℝ) : index t (a+4*t) = index t a + 2 := by
  rw [index_iff ht, offset_add]
  exact at_index ht a

theorem fold_add (ht : 0 < t) (a : ℝ) : fold t (a+4*t) = fold t a := by
  unfold fold chart
  rw [index_add ht, offset_add, show (index t a+2)%2 = index t a%2 by omega]

theorem speed_add (ht : 0 < t) (a v : ℝ) : speed t (a+4*t) v = speed t a v := by
  unfold speed sign
  rw [fold_add ht, index_add ht, show (index t a+2)%2 = index t a%2 by omega]

theorem fold_sub (ht : 0 < t) (a : ℝ) : fold t (a-4*t) = fold t a := by
  simpa only [sub_add_cancel] using (fold_add ht (a-4*t)).symm

theorem speed_sub (ht : 0 < t) (a v : ℝ) : speed t (a-4*t) v = speed t a v := by
  simpa only [sub_add_cancel] using (speed_add ht (a-4*t) v).symm

end Jammed.Plane.Reflect.Scalar
