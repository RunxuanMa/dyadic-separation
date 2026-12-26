import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Local algebra for SplitPeaks.md. No limiting or global matching hypothesis
is used in these lemmas. The full geometric comparison is analytic. -/
noncomputable section

namespace Separation.Square.InfiniteJumps.Split

def G (A w : ℝ) : ℝ := w * (A - w)

/-- A backwards recursion supplies a chain of arbitrary finite length. -/
def level : ℕ → ℝ
  | 0 => 1
  | n+1 => level n ^ 2 / 8

lemma level_range (n : ℕ) : 0 < level n ∧ level n ≤ 1 := by
  induction n with
  | zero => norm_num [level]
  | succ n ih =>
    rw [level]
    constructor
    · have := ih.1
      positivity
    · nlinarith [ih.1, ih.2]

lemma interlace (n : ℕ) :
    level (n+1) < level n ^ 2 / 4 ∧ level n ^ 2 / 4 < level n := by
  obtain ⟨hp,hu⟩ := level_range n
  rw [level]
  constructor <;> nlinarith [sq_pos_of_pos hp]

lemma triple (A u v : ℝ) :
    G A (A*u) + G A (A*(v-u)) + G A (A*(1-v)) =
    -2*A^2*(u^2 + v^2 - v - u*v) := by
  unfold G
  ring

lemma triple_bound {A u v : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v) (hc : v ≤ u^2/4) :
    G A (A*u) + G A (A*(v-u)) + G A (A*(1-v)) ≤ -(A^2*u^2) := by
  rw [triple]
  have h : u^2 ≤ 2*(u^2 + v^2 - v - u*v) := by
    nlinarith [mul_le_mul_of_nonneg_right hu hv, sq_nonneg v]
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg A)]

/-- The middle entry pays for the two outside entries as well as the
prescribed negative total. This permits setting a zero-cost end to zero. -/
theorem compensate {A u v θ δ left right mass : ℝ}
    (ha : 9 ≤ A) (ht : 5 ≤ θ) (hu : u ≤ 1)
    (hv : 0 ≤ v) (hc : v ≤ u^2/4)
    (hd : 0 < δ) (he : δ ≤ u^2) (hm : mass ≤ δ)
    (hl : left ≤ θ * G A (A*u) + δ) (hr : right ≤ θ * G A (A*(1-v)) + δ) :
    θ * G A (A*(v-u)) + δ ≤ -mass - left - right := by
  have h := mul_le_mul_of_nonneg_left (triple_bound (A := A) hu hv hc)
    (show 0 ≤ θ by linarith)
  have hi : 81 ≤ A^2 := by nlinarith
  have hj : 405 ≤ θ*A^2 :=
    le_trans (by norm_num : (405 : ℝ) ≤ 5*81)
      (mul_le_mul ht hi (by norm_num) (by linarith))
  linarith [mul_le_mul_of_nonneg_right hj (sq_nonneg u)]

/-- Any triple with these signs can be counted in full if a window
retains the middle point and cuts away only a zero end. -/
theorem end_cuts (left right mass : ℝ) :
    (left = 0 → (-mass-left-right)+right = -mass) ∧
    (right = 0 → left+(-mass-left-right) = -mass) := by
  constructor <;> intro h <;> linarith

/-- A direct small-perturbation estimate on both binary levels. -/
theorem binary_error {A H H₀ r θ : ℝ}
    (ha : |A| ≤ 10) (ht : |θ| ≤ 6)
    (h₀ : H₀ = 0 ∨ H₀ = A) (hr : r ≤ 1)
    (hh : |H-H₀| ≤ r/400) :
    |θ * G A H| ≤ 16/100 * r := by
  have hp : 0 ≤ r := by linarith [abs_nonneg (H-H₀)]
  have h : |G A H| ≤ r/400 * (1001/100) := by
    unfold G
    rw [abs_mul]
    rcases h₀ with h₀|h₀
    · rw [h₀, sub_zero] at hh
      apply mul_le_mul hh _ (abs_nonneg _) (by positivity)
      linarith [abs_sub A H]
    · rw [h₀, abs_sub_comm] at hh
      rw [mul_comm |H|]
      apply mul_le_mul hh _ (abs_nonneg _) (by positivity)
      linarith [abs_sub_abs_le_abs_sub A H, abs_sub_abs_le_abs_sub H A,
        abs_sub_comm H A]
  rw [abs_mul]
  linarith [mul_le_mul ht h (abs_nonneg _) (by norm_num)]

/-- Exact transport of cuts, in any commutative ring in which T² = 1. -/
theorem short_cut {R : Type*} [CommRing R] (T c j : R) (ht : T^2 = 1) :
    let q := T * (c+j)
    T*q = c+j ∧ T*(q+1) = c+(T+1)+j-1 ∧
    T*(q-T) = c+j-1 ∧ T*(q+1-T) = c+(T+1)+j-2 := by
  dsimp
  have hh : T*T = 1 := by rw [← sq, ht]
  rw [← mul_assoc, hh, one_mul, mul_add T (T * _), ← mul_assoc, hh, one_mul,
    mul_sub T (T * _), ← mul_assoc, hh, one_mul,
    mul_sub, mul_add, ← mul_assoc, hh, one_mul]
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> ring

end Separation.Square.InfiniteJumps.Split
