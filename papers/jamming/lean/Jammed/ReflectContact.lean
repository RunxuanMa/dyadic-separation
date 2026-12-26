import Jammed.ReflectScalar

/-! # A unit contact cannot cross a reflection wall strictly

The two endpoints of each scalar projection lie in a common closed
cell. Its sign applies simultaneously to the coordinate difference
and the two projected velocities, even if one point lies on a wall.
-/

noncomputable section
namespace Jammed.Plane.Reflect.Scalar

def Gap (t a : ℝ) := (a = 0 ∨ 1 ≤ a) ∧ (a = 2*t ∨ 1 ≤ 2*t-a)

variable {t a b : ℝ}

private theorem gaps (ht : 0 < t) (h : Gap t (fold t a)) :
    (offset t (index t a) a = 0 ∨ 1 ≤ offset t (index t a) a) ∧
     1 ≤ 2*t-offset t (index t a) a := by
  obtain ⟨_,hu⟩ := at_index ht a
  unfold Gap fold chart at h
  split at h
  · exact ⟨h.1, h.2.resolve_left hu.ne⟩
  · constructor
    · rcases h.2 with he | he
      · left
        linarith only [he]
      · right
        linarith only [he]
    · exact h.1.resolve_left (by linarith only [hu])

private theorem fit (ht : 0 < t) (ha : Gap t (fold t a)) (hb : Gap t (fold t b))
    (hd : b-a < 2) (hi : index t a < index t b) : On t (index t a) b := by
  have hu := (gaps ht ha).2
  have hv := (gaps ht hb).1
  have hx := (at_index ht a).1
  have hy := (at_index ht b).1
  have hw : 1 ≤ 2*t := by linarith only [hx,hu]
  have eq : index t b = index t a + 1 := by
    by_contra he
    have hl : (index t a : ℝ) + 2 ≤ (index t b : ℝ) := by
      exact_mod_cast (show index t a + 2 ≤ index t b by omega)
    have hm := mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*t by linarith only [ht])
    unfold offset at hu hy
    linarith only [hm, hu, hy, hw, hd]
  rw [eq] at hv
  unfold On
  unfold offset at hu hv ⊢
  rw [Int.cast_add, Int.cast_one] at hv
  rcases hv with hv | hv
  · constructor <;> linarith only [hv, ht]
  · linarith only [hv, hu, hd]

theorem common (ht : 0 < t) (ha : Gap t (fold t a)) (hb : Gap t (fold t b))
    (hd : |b-a| < 2) : ∃ i : ℤ, On t i a ∧ On t i b := by
  rcases lt_trichotomy (index t a) (index t b) with hi | hi | hi
  · exact ⟨_, on_index ht a, fit ht ha hb (abs_lt.mp hd).2 hi⟩
  · exact ⟨_, on_index ht a, by rw [hi]; exact on_index ht b⟩
  · exact ⟨_, fit ht hb ha (by linarith only [(abs_lt.mp hd).1]) hi, on_index ht b⟩

theorem contact (ht : 0 < t) (ha : Gap t (fold t a)) (hb : Gap t (fold t b))
    (hd : |b-a| < 2) (u v : ℝ) :
    (fold t b - fold t a)^2 = (b-a)^2 ∧
    (b-a)*(speed t b v - speed t a u) =
    (fold t b - fold t a)*(project t (fold t b) v - project t (fold t a) u) := by
  obtain ⟨i,hx,hy⟩ := common ht ha hb hd
  have he : fold t b - fold t a = sign i (b-a) := by
    rw [fold_on ht hy, fold_on ht hx]
    unfold chart sign offset
    split <;> ring
  rw [speed_on ht hy, speed_on ht hx, he]
  unfold sign
  split <;> constructor <;> ring

end Jammed.Plane.Reflect.Scalar
