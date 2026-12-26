import Jammed.ReflectProjection
import Jammed.ReflectPeriod
import Jammed.ReflectSymmetry

/-! # The reflected velocity field -/

noncomputable section
namespace Jammed.Plane.Reflect
open Scalar Refinement

def field (t : ℝ) (V : Pt → Pt) (x : Pt) : Pt :=
  UV (speed t (X x) (X (V (inward t x)))) (speed t (Y x) (Y (V (inward t x))))

theorem X_field (t : ℝ) (V : Pt → Pt) (x : Pt) :
    X (field t V x) = speed t (X x) (X (V (inward t x))) := X_UV _ _

theorem Y_field (t : ℝ) (V : Pt → Pt) (x : Pt) :
    Y (field t V x) = speed t (Y x) (Y (V (inward t x))) := Y_UV _ _

variable {t : ℝ} {x : Pt}

theorem field_cut (ht : 0 < t) (V : Pt → Pt) (h : BoxUV t x) :
    field t V x = clip t V x := by
  rw [field, clip, inward_id ht h, speed_id ht (a := X x) h.1, speed_id ht (a := Y x) h.2]

theorem field_periodX (ht : 0 < t) (V : Pt → Pt) (x : Pt) :
    field t V (x + (4*t,0)) = field t V x := by
  have h₁ : X (x + (4*t,0)) = X x + 4*t := by
    simp only [X, Prod.fst_add, Prod.snd_add]
    ring
  have h₂ : Y (x + (4*t,0)) = Y x + 4*t := by
    simp only [Y, Prod.fst_add, Prod.snd_add]
    ring
  have h₃ : inward t (x + (4*t,0)) = inward t x := by
    unfold inward
    rw [h₁, h₂, fold_add ht, fold_add ht]
  unfold field
  rw [h₁, h₂, h₃, speed_add ht, speed_add ht]

theorem field_periodY (ht : 0 < t) (V : Pt → Pt) (x : Pt) :
    field t V (x + (0,4*t)) = field t V x := by
  have h₁ : X (x + (0,4*t)) = X x + 4*t := by
    simp only [X, Prod.fst_add, Prod.snd_add]
    ring
  have h₂ : Y (x + (0,4*t)) = Y x - 4*t := by
    simp only [Y, Prod.fst_add, Prod.snd_add]
    ring
  have h₃ : inward t (x + (0,4*t)) = inward t x := by
    unfold inward
    rw [h₁, h₂, fold_add ht, fold_sub ht]
  unfold field
  rw [h₁, h₂, h₃, speed_add ht, speed_sub ht]

theorem field_positive (ht : 0 < t) (V : Pt → Pt) (x : Pt) (hx : x.1 = x.2) :
    (field t V x).1 = (field t V x).2 := by
  have h : Y x = 0 := sub_eq_zero.mpr hx
  apply sub_eq_zero.mp
  change Y (field t V x) = 0
  rw [Y_field, h, speed_id ht ⟨le_rfl, by linarith only [ht]⟩, project_end (Or.inl rfl)]

theorem field_negative (ht : 0 < t) (V : Pt → Pt) (x : Pt) (hx : x.1 = -x.2) :
    (field t V x).1 = -(field t V x).2 := by
  have h : X x = 0 := by rw [X, hx, neg_add_cancel]
  apply eq_neg_of_add_eq_zero_left
  change X (field t V x) = 0
  rw [X_field, h, speed_id ht ⟨le_rfl, by linarith only [ht]⟩, project_end (Or.inl rfl)]

end Jammed.Plane.Reflect
