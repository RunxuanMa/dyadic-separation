import Separation.JumpPhases
import Separation.JumpPackError

/-! # Replacing the full capacity of a largest packing by a regular grid

A phase average compares the two normalized energies at the *same* occupied
mass a. No regularity of the density maximizer enters this comparison.
-/
noncomputable section
namespace Separation.Square.Jump
open JumpWeights JumpPeriod
variable {n m : ℕ} {t a : ℝ} {P : Finset Plane}

theorem grid_error (ht : 0 < t) (hm : 0 < m) (hp : Pack t P)
    (hmax : ∀ Q, Pack t Q → Q.card ≤ P.card) (hc : 0 < P.card)
    (ha : 0 < a) (ha' : a ≤ 1) :
    |optimum (fun i : P => i.val) (prob P) a / a^2 -
      optimum (grid m) (prob (Cell m)) a / a^2| ≤ 2*(13*t+6/(m:ℝ))/a := by
  obtain ⟨f,g,hf,hg,hcost⟩ := match_grid ht hm hp hmax hc
  have hs := hf.total.symm.trans (hg.total.trans (sum_prob hm))
  have he := transport_optimum (prob_nonneg _) hs (prob_nonneg _) ⟨ha.le,ha'⟩
    (prob_nonneg _) hf hg (fun i : P => i.val) (grid m)
  rw [← sub_div,abs_div,abs_of_pos (pow_pos ha 2),div_le_div_iff₀ (pow_pos ha 2) ha]
  refine (mul_le_mul_of_nonneg_right he ha.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hcost (sq_nonneg a)]

/-- The side of the auxiliary grid may increase as fast as desired. -/
def benchmark (n : ℕ) := optimum (grid (8*n)) (prob (Cell (8*n)))

lemma triangle_err {x y z v e₁ e₂ e₃ : ℝ} (h₁ : |x-y| ≤ e₁) (h₂ : |y-z| ≤ e₂)
    (h₃ : |z-v| ≤ e₃) : |x-v| ≤ e₁+e₂+e₃ := by
  rw [abs_le] at *
  constructor <;> linarith

end Separation.Square.Jump
