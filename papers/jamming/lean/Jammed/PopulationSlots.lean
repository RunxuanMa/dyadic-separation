import Jammed.PopulationSymmetry
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Independent choices of fillings

Each letter names a local pattern, with a nonnegative integer population.
The coefficient identity counts words of prescribed total population.
An injective geometric realization is an explicit hypothesis in the
passage from words to configurations, before taking square symmetries.
-/

noncomputable section
namespace Jammed.Population.Slots
open Finset Polynomial

variable {α : Type*} [Fintype α]

/-- Weight enumerator of one cavity, with one term for each choice. -/
def inventory (p : α → ℕ) : ℕ[X] := ∑ x, X ^ p x

/-- A word of length h with population exactly k. -/
abbrev Word (p : α → ℕ) (h k : ℕ) := {f : Fin h → α // k = ∑ i, p (f i)}

/-- Exact labeled count with no asymptotic or coprimality hypothesis. -/
theorem card_word (p : α → ℕ) (h k : ℕ) :
    Fintype.card (Word p h k) = ((inventory p)^h).coeff k := by
  have expand : (inventory p)^h = ∑ f : Fin h → α, (X : ℕ[X]) ^ ∑ i, p (f i) := by
    calc
      _ = ∏ _ : Fin h, inventory p := by rw [prod_const, card_fin]
      _ = ∑ f : Fin h → α, ∏ i, (X : ℕ[X]) ^ p (f i) :=
        Fintype.prod_sum (κ := fun _ : Fin h => α) (fun _ a => (X : ℕ[X]) ^ p a)
      _ = _ := by simp only [prod_pow_eq_pow_sum]
  unfold Word
  rw [expand, finset_sum_coeff, Fintype.card_subtype, card_filter]
  simp only [coeff_X_pow]

/-- A factor of two per compulsory binary cell, and one independent word
for the other cavities. The input family need not be closed under symmetry. -/
theorem independent {p : α → ℕ} {h k b : ℕ} (W : ℝ)
    (f : ((Fin b → Bool) × Word p h k) → Finset (ℝ × ℝ)) (hf : Function.Injective f) :
    ∃ S : Finset (Finset (ℝ × ℝ)), (∀ X ∈ S, ∃ t, f t = X) ∧
      (∀ X ∈ S, ∀ Y ∈ S, Equivalent W X Y → X = Y) ∧
      2^b * ((inventory p)^h).coeff k ≤ 8 * S.card := by
  obtain ⟨S,hS,hu,_,hc⟩ := square_representatives W (univ.image f)
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, card_word] at hc
  exact ⟨S,fun X hX => by simpa using hS hX,hu,hc⟩

end Jammed.Population.Slots
