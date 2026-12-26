import Jammed.VacancyBasic

/-! # Local equilibrium around each independent vacancy

Work in any triple of coordinate directions. Eight sign choices give
eight triangles on the twelve neighbours of a vacancy. Their contact
inequalities show that the sum of rates on the twelve absent edges is
nonnegative, for any extension of the velocity to the vacant point.
-/

noncomputable section
namespace Jammed.Vacancy
open Finset

variable {d m : ℕ} {p : Point d} {i j k : Fin d} {a b c : ℤ}
  {D : Finset (Point d)} {v : Velocity d}

/-- Four outgoing directions in a coordinate plane. -/
def four (f : ℤ → ℤ → ℝ) : ℝ :=
  f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1)

lemma four_nonneg {f : ℤ → ℤ → ℝ} (h : ∀ a b, sign a → sign b → 0 ≤ f a b) :
    0 ≤ four f :=
  add_nonneg (add_nonneg (add_nonneg (h _ _ pos_sign pos_sign) (h _ _ pos_sign neg_sign))
    (h _ _ neg_sign pos_sign)) (h _ _ neg_sign neg_sign)

lemma four_zero {f : ℤ → ℤ → ℝ} (h : ∀ a b, sign a → sign b → 0 ≤ f a b)
    (hz : four f = 0) (ha : sign a) (hb : sign b) : f a b = 0 := by
  have h₁ := h _ _ pos_sign pos_sign
  have h₂ := h _ _ pos_sign neg_sign
  have h₃ := h _ _ neg_sign pos_sign
  have h₄ := h _ _ neg_sign neg_sign
  unfold four at hz
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> linarith

private lemma side_rate (C : Independent m D) (R : Rows m D v) (hp : p ∈ D)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : sign a) (hb : sign b) (hc : sign c) :
    0 ≤ proj v (step p i k a c) j k (-b) c - proj v (step p i j a b) j k (-b) c := by
  have h := R.edge _ (C.shell hp hij ha hb) j k hjk _ _ hb.neg hc (by
    rw [step_side]
    exact C.shell hp hik ha hc)
  rwa [rate, step_side] at h

/-- The three edge rates of the triangle, grouped by the three rays from `p`. -/
private def triangle (v : Velocity d) (p : Point d) (i j k : Fin d) (a b c : ℤ) : ℝ :=
  rate v p i j a b + rate v p i k a c + rate v p j k b c -
    2 * (c * (v (step p i j a b) k - v p k) +
      b * (v (step p i k a c) j - v p j) + a * (v (step p j k b c) i - v p i))

private lemma triangle_nonneg (C : Independent m D) (R : Rows m D v) (hp : p ∈ D)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ha : sign a) (hb : sign b) (hc : sign c) :
    0 ≤ triangle v p i j k a b c := by
  have h₁ := side_rate C R hp hij hik hjk ha hb hc
  have h₂ := side_rate C R hp hij.symm hjk hik hb ha hc
  have h₃ := side_rate C R hp hik.symm hjk.symm hij hc ha hb
  rw [step_swap p j i] at h₂
  rw [step_swap p k i, step_swap p k j] at h₃
  simp only [triangle, rate, proj, Int.cast_neg] at h₁ h₂ h₃ ⊢
  linarith only [h₁, h₂, h₃]

/-- All twelve missing radial contacts in one triple of directions. -/
theorem shell_nonneg (C : Independent m D) (R : Rows m D v) (hp : p ∈ D)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    0 ≤ four (rate v p i j) + four (rate v p i k) + four (rate v p j k) := by
  have h := fun {a b c} => triangle_nonneg (a := a) (b := b) (c := c) C R hp hij hik hjk
  have h₁ := h pos_sign pos_sign pos_sign
  have h₂ := h pos_sign pos_sign neg_sign
  have h₃ := h pos_sign neg_sign pos_sign
  have h₄ := h pos_sign neg_sign neg_sign
  have h₅ := h neg_sign pos_sign pos_sign
  have h₆ := h neg_sign pos_sign neg_sign
  have h₇ := h neg_sign neg_sign pos_sign
  have h₈ := h neg_sign neg_sign neg_sign
  simp only [triangle, Int.cast_one, Int.cast_neg] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  unfold four
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]

end Jammed.Vacancy
