import Jammed.ReflectBase

/-! # Folding a real coordinate to the closed interval from 0 to 2t

Alternating cells have opposite signs. Velocity is first projected to
zero at an endpoint. This makes both signs agree on their common wall.
-/

noncomputable section
namespace Jammed.Plane.Reflect.Scalar

def BoundaryPoint (t a : ℝ) := a = 0 ∨ a = 2*t

def project (t a v : ℝ) := if a = 0 ∨ a = 2*t then 0 else v

def index (t a : ℝ) : ℤ := ⌊a/(2*t)⌋

def offset (t : ℝ) (i : ℤ) (a : ℝ) := a-(i:ℝ)*(2*t)

def On (t : ℝ) (i : ℤ) (a : ℝ) := 0 ≤ offset t i a ∧ offset t i a ≤ 2*t

def chart (t : ℝ) (i : ℤ) (a : ℝ) :=
  if i%2 = 0 then offset t i a else 2*t - offset t i a

def sign (i : ℤ) (v : ℝ) := if i%2 = 0 then v else -v

def fold (t a : ℝ) := chart t (index t a) a

def speed (t a v : ℝ) := sign (index t a) (project t (fold t a) v)

variable {t a : ℝ} {i : ℤ}

theorem project_end (h : BoundaryPoint t a) (v : ℝ) : project t a v = 0 :=
  if_pos h

theorem project_other (h : ¬BoundaryPoint t a) (v : ℝ) : project t a v = v :=
  if_neg h

theorem index_iff (ht : 0 < t) :
    index t a = i ↔ 0 ≤ offset t i a ∧ offset t i a < 2*t := by
  have hw : 0 < 2*t := by linarith only [ht]
  rw [index, Int.floor_eq_iff, le_div_iff₀ hw, div_lt_iff₀ hw]
  unfold offset
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem at_index (ht : 0 < t) (a : ℝ) :
    0 ≤ offset t (index t a) a ∧ offset t (index t a) a < 2*t :=
  (index_iff ht).mp rfl

theorem on_index (ht : 0 < t) (a : ℝ) : On t (index t a) a :=
  ⟨(at_index ht a).1, (at_index ht a).2.le⟩

theorem fold_bounds (ht : 0 < t) (a : ℝ) : 0 ≤ fold t a ∧ fold t a ≤ 2*t := by
  obtain ⟨h₁,h₂⟩ := on_index ht a
  unfold fold chart
  split
  · exact ⟨h₁,h₂⟩
  · constructor <;> linarith only [h₁,h₂]

theorem right_end (ht : 0 < t) (h : offset t i a = 2*t) :
    index t a = i+1 ∧ offset t (i+1) a = 0 := by
  have he : offset t (i+1) a = 0 := by
    unfold offset at *
    rw [Int.cast_add, Int.cast_one]
    linarith only [h]
  exact ⟨(index_iff ht).mpr (by rw [he]; exact ⟨le_rfl, by linarith only [ht]⟩), he⟩

theorem fold_on (ht : 0 < t) (h : On t i a) : fold t a = chart t i a := by
  unfold fold
  rcases h.2.eq_or_lt with he | hl
  · obtain ⟨hi,hz⟩ := right_end ht he
    rw [hi]
    unfold chart
    rw [he, hz]
    split_ifs <;> first | omega | ring
  · rw [(index_iff ht).mpr ⟨h.1,hl⟩]

theorem speed_on (ht : 0 < t) (h : On t i a) (v : ℝ) :
    speed t a v = sign i (project t (fold t a) v) := by
  unfold speed
  rcases h.2.eq_or_lt with he | hl
  · have hw : BoundaryPoint t (fold t a) := by
      rw [fold_on ht h]
      unfold chart BoundaryPoint
      rw [he]
      split <;> simp
    rw [project_end hw]
    simp [sign]
  · rw [(index_iff ht).mpr ⟨h.1,hl⟩]

theorem on_zero (h : 0 ≤ a ∧ a ≤ 2*t) : On t 0 a := by
  simpa only [On, offset, Int.cast_zero, zero_mul, sub_zero] using h

theorem fold_id (ht : 0 < t) (h : 0 ≤ a ∧ a ≤ 2*t) : fold t a = a := by
  rw [fold_on ht (on_zero h)]
  simp [chart, offset]

theorem speed_id (ht : 0 < t) (h : 0 ≤ a ∧ a ≤ 2*t) (v : ℝ) :
    speed t a v = project t a v := by
  rw [speed_on ht (on_zero h), fold_id ht h]
  simp [sign]

end Jammed.Plane.Reflect.Scalar
