import Mathlib.Data.Real.Sqrt
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # Filling a prescribed population

The finite allocation theorem uses at most six four-disk holes.
The surface error in a square array is linear in the number of cells
along its side. All estimates are independent of the geometry.
-/

noncomputable section
namespace Jammed.Population
open Filter

/-- Choose the least nonnegative residue of twice the deficit modulo seven. -/
theorem allocate {D H : ℕ} (hD : 24 ≤ D) (hH : D + 18 ≤ 7 * H) :
    ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ H ∧ 4 * a + 7 * b = D ∧ D ≤ 7 * b + 24 := by
  refine ⟨(2 * D) % 7, (D - 4 * ((2 * D) % 7)) / 7, ?_⟩
  omega

/-- The slack hypotheses include the boundary rows, six exceptional
holes and rounding. The coefficient `η` is independent of the population. -/
theorem allocate_square {m n : ℕ} {η : ℝ} (hm : 2 ≤ m) (hη : 0 < η)
    (hl : 23 * (m:ℝ)^2 + 4 * m + 24 + η * n ≤ n)
    (hu : (n:ℝ) + 10 * m + 11 ≤ 30 * (m:ℝ)^2) :
    ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ (m - 1)^2 ∧
      23*m^2 + 4*m + 4*a + 7*b = n ∧ (η / 7) * (n:ℝ) ≤ b := by
  have hηn : 0 ≤ η * n := by positivity
  have hlo : 23*m^2 + 4*m + 24 ≤ n := by
    exact_mod_cast show 23 * (m:ℝ)^2 + 4 * m + 24 ≤ n by linarith only [hl, hηn]
  have hup : n + 10 * m + 11 ≤ 30 * m^2 := by exact_mod_cast hu
  have hsq : (m - 1)^2 + 2 * m = m^2 + 1 := by
    have he : m - 1 + 1 = m := by omega
    calc
      _ = (m - 1)^2 + 2 * (m - 1 + 1) := by rw [he]
      _ = (m - 1 + 1)^2 + 1 := by ring
      _ = _ := by rw [he]
  obtain ⟨a, b, ha, hab, he, hb⟩ :=
    allocate (D := n - (23*m^2 + 4*m)) (H := (m - 1)^2) (by omega) (by omega)
  have he' : 23*m^2 + 4*m + 4*a + 7*b = n := by omega
  have hb' : (n:ℝ) ≤ 23*(m:ℝ)^2 + 4*m + 7*b + 24 := by
    exact_mod_cast show n ≤ 23*m^2 + 4*m + 7*b + 24 by omega
  exact ⟨a, b, ha, hab, he', by linarith only [hl, hb']⟩

/-- A real constant is eventually bounded by a positive multiple of √n. -/
theorem eventually_sqrt_mul {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b ≤ a * Real.sqrt n := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop ((b / a)^2))] with n hn
  apply (div_le_iff₀' ha).mp
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  exact hn

/-- A fixed positive linear slack in n absorbs both surface and constant terms. -/
theorem eventually_slack {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (d : ℝ) :
    ∀ᶠ n : ℕ in atTop, d * Real.sqrt n + b ≤ a * n := by
  filter_upwards [eventually_sqrt_mul ha (d + b), eventually_sqrt_mul zero_lt_one 1]
    with n hn hs
  rw [one_mul] at hs
  have h := mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg n)
  rw [mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  linarith only [h, mul_le_mul_of_nonneg_left hs hb]

/-- In a normalized interval strictly inside the two population thresholds,
all sufficiently large arrays allow a filling with linearly many sevens. -/
theorem allocate_band {u v q : ℝ} (hu : 0 < u) (hq : 0 ≤ q)
    (hlo : 1 < 30 * u^2) (hhi : 23 * v^2 < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, u * Real.sqrt n - q ≤ m →
      (m:ℝ) ≤ v * Real.sqrt n - q →
      2 ≤ m ∧ ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ (m - 1)^2 ∧
        23*m^2 + 4*m + 4*a + 7*b = n ∧
        ((1 - 23*v^2) / 14) * (n:ℝ) ≤ b := by
  have hη : 0 < (1 - 23*v^2) / 2 := by linarith only [hhi]
  have hβ : 0 < 30*u^2 - 1 := by linarith only [hlo]
  filter_upwards [eventually_sqrt_mul hu (2 + q),
    eventually_slack hη (show (0:ℝ) ≤ 24 by norm_num) (4*v),
    eventually_slack hβ (show 0 ≤ 30*q^2 + 11 by positivity) ((60*q + 10)*v)]
      with n hs hlow hhigh
  intro m hm₁ hm₂
  have hm : 2 ≤ m := by
    exact_mod_cast show (2:ℝ) ≤ m by linarith only [hs, hm₁]
  have hn : (Real.sqrt n)^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hmax : (m:ℝ) ≤ v * Real.sqrt n := by linarith only [hm₂, hq]
  have hm2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmax 2
  rw [mul_pow, hn] at hm2
  have hu2 := pow_le_pow_left₀ (by positivity : 0 ≤ u * Real.sqrt n)
    (show u * Real.sqrt n ≤ (m:ℝ) + q by linarith only [hm₁]) 2
  rw [mul_pow, hn] at hu2
  have hmq := mul_le_mul_of_nonneg_left hmax hq
  have hl : 23*(m:ℝ)^2 + 4*m + 24 + ((1 - 23*v^2) / 2)*n ≤ n := by
    linarith only [hm2, hmax, hlow]
  have hr : (n:ℝ) + 10*m + 11 ≤ 30*(m:ℝ)^2 := by
    linarith only [hu2, hmq, hmax, hhigh]
  have hal := allocate_square hm hη hl hr
  rw [show (1 - 23*v^2) / 2 / 7 = (1 - 23*v^2) / 14 by ring] at hal
  exact ⟨hm, hal⟩

end Jammed.Population
