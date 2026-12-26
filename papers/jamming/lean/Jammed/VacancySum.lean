import Jammed.VacancyShell

/-! # Summing directed contact quantities on the full array

Each allowed signed direction has a reverse, possibly based at another
point. Working with directed edges avoids any choice of an orientation.
-/

noncomputable section
namespace Jammed.Vacancy
open Finset

variable {d m : ℕ} {i j : Fin d} {a b : ℤ}

abbrev Quantity (d : ℕ) := Point d → ℤ → ℤ → ℝ

def reverse (i j : Fin d) (f : Quantity d) : Quantity d :=
  fun p a b => f (step p i j a b) (-a) (-b)

def outgoing (m : ℕ) (i j : Fin d) (f : Quantity d) (p : Point d) : ℝ :=
  four fun a b => if step p i j a b ∈ full d m then f p a b else 0

def total (m : ℕ) (i j : Fin d) (f : Quantity d) : ℝ :=
  ∑ p ∈ full d m, outgoing m i j f p

lemma total_add (m : ℕ) (i j : Fin d) (f g : Quantity d) :
    total m i j (fun p a b => f p a b + g p a b) =
      total m i j f + total m i j g := by
  unfold total
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  have ht (q : Prop) [Decidable q] (x y : ℝ) :
      (if q then x+y else 0) = (if q then x else 0) + (if q then y else 0) := by
    split <;> simp
  simp only [outgoing, four, ht]
  ring

lemma total_congr {f g : Quantity d}
    (he : ∀ p a b, sign a → sign b → f p a b = g p a b) :
    total m i j f = total m i j g := by
  apply sum_congr rfl
  intro p _
  simp only [outgoing, four, he p _ _ pos_sign pos_sign, he p _ _ pos_sign neg_sign,
    he p _ _ neg_sign pos_sign, he p _ _ neg_sign neg_sign]

private lemma reverse_one (m : ℕ) (i j : Fin d) (f : Quantity d) (a b : ℤ) :
    (∑ p ∈ full d m, if step p i j a b ∈ full d m then reverse i j f p a b else 0) =
    (∑ p ∈ full d m, if step p i j (-a) (-b) ∈ full d m then f p (-a) (-b) else 0) := by
  rw [← sum_filter, ← sum_filter]
  apply sum_nbij' (fun p => step p i j a b) (fun p => step p i j (-a) (-b))
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).2, by
      rw [step_return]
      exact (mem_filter.mp hp).1⟩
  · intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).2, by
      simpa only [neg_neg] using
        (show step (step p i j (-a) (-b)) i j (-(-a)) (-(-b)) ∈ full d m from
          by rw [step_return]; exact (mem_filter.mp hp).1)⟩
  · intro p _
    exact step_return p i j a b
  · intro p _
    simpa only [neg_neg] using step_return p i j (-a) (-b)
  intro p _
  rfl

lemma total_reverse (m : ℕ) (i j : Fin d) (f : Quantity d) :
    total m i j (reverse i j f) = total m i j f := by
  simp only [total, outgoing, four, sum_add_distrib, reverse_one, neg_neg]
  ring

/-- Full edge rates, outward projections, missing rates, and surviving rates. -/
def raw (v : Velocity d) (i j : Fin d) : Quantity d := fun p => rate v p i j
def load (v : Velocity d) (i j : Fin d) : Quantity d := fun p => proj v p i j

def lost (D : Finset (Point d)) (v : Velocity d) (i j : Fin d) : Quantity d :=
  fun p a b => if p ∈ D then rate v p i j a b else 0

def kept (D : Finset (Point d)) (v : Velocity d) (i j : Fin d) : Quantity d :=
  fun p a b => if p ∈ D ∨ step p i j a b ∈ D then 0 else rate v p i j a b

variable {D : Finset (Point d)} {v : Velocity d}

lemma reverse_rate (v : Velocity d) (p : Point d) (i j : Fin d) (a b : ℤ) :
    rate v (step p i j a b) i j (-a) (-b) = rate v p i j a b := by
  simp only [rate, proj, step_return, Int.cast_neg]
  ring

lemma total_raw (m : ℕ) (i j : Fin d) (v : Velocity d) :
    total m i j (raw v i j) + 2 * total m i j (load v i j) = 0 := by
  have h := total_reverse m i j (load v i j)
  rw [two_mul]
  conv_lhs => rhs; rhs; rw [← h]
  rw [← total_add, ← total_add]
  have he : total m i j (fun p a b => raw v i j p a b +
        (load v i j p a b + reverse i j (load v i j) p a b)) =
      total m i j (fun _ _ _ => 0) := by
    apply total_congr
    intro p a b _ _
    simp only [raw, rate, load, reverse, proj, Int.cast_neg]
    ring
  rw [he]
  simp [total, outgoing, four]

lemma total_split (C : Independent m D) (hij : i ≠ j) (v : Velocity d) :
    total m i j (raw v i j) =
      total m i j (kept D v i j) + 2 * total m i j (lost D v i j) := by
  have h := total_reverse m i j (lost D v i j)
  rw [two_mul]
  conv_rhs => rhs; rhs; rw [← h]
  rw [← total_add, ← total_add]
  apply total_congr
  intro p a b ha hb
  simp only [raw, kept, lost, reverse, reverse_rate]
  by_cases hp : p ∈ D
  · simp [hp, C.apart p hp _ _ hij a b ha hb]
  by_cases hq : step p i j a b ∈ D <;> simp [hp, hq]

end Jammed.Vacancy
