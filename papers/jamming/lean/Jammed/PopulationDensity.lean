import Jammed.PopulationGrid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Converting the mesh of side indices to a mesh of densities

The inverse profile is `sqrt (P / φ)`, where `P = π / (4 L²)`.
All estimates below are algebraic, including the modulus of continuity.
-/

noncomputable section
namespace Jammed.Population
open Filter

/-- Radius after allowing a half-diameter on each wall of the square. -/
def radius (L : ℝ) (m : ℕ) : ℝ := 1 / (2 * ((m:ℝ) * L + 1))

/-- Occupied fraction at the given population and side index. -/
def density (L : ℝ) (n m : ℕ) : ℝ := (n:ℝ) * Real.pi * (radius L m)^2

theorem radius_pos {L : ℝ} (hL : 0 < L) (m : ℕ) : 0 < radius L m := by
  unfold radius
  positivity

theorem radius_strictAnti {L : ℝ} (hL : 0 < L) : StrictAnti (radius L) := by
  intro a b hab
  apply one_div_lt_one_div_of_lt (by positivity)
  have h : (a:ℝ) < b := by exact_mod_cast hab
  exact mul_lt_mul_of_pos_left (add_lt_add_right (mul_lt_mul_of_pos_right h hL) _)
    (by norm_num)

/-- The normalized density profile, decreasing on the positive axis. -/
def profile (P t : ℝ) : ℝ := P / t^2

theorem density_eq {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    density L n m = profile (Real.pi / (4 * L^2)) (point (1 / L) n m) := by
  unfold density radius profile point
  rw [div_pow ((m:ℝ) + 1 / L), Real.sq_sqrt (Nat.cast_nonneg _)]
  have hm : 0 < (m:ℝ) * L + 1 := by positivity
  have hm' : 0 < (m:ℝ) + 1 / L := by positivity
  field_simp
  ring

theorem profile_anti {P x y : ℝ} (hP : 0 < P) (hx : 0 < x) (hxy : x ≤ y) :
    profile P y ≤ profile P x :=
  div_le_div_of_nonneg_left hP.le (by positivity) (pow_le_pow_left₀ hx.le hxy 2)

theorem profile_sqrt {P t : ℝ} (hP : 0 < P) (ht : 0 < t) :
    profile P (Real.sqrt (P / t)) = t := by
  rw [profile, Real.sq_sqrt (by positivity)]
  field_simp

theorem root_anti {P x y : ℝ} (hP : 0 < P) (hx : 0 < x) (hxy : x < y) :
    Real.sqrt (P / y) < Real.sqrt (P / x) := by
  have hy := hx.trans hxy
  exact Real.sqrt_lt_sqrt (by positivity) (div_lt_div_of_pos_left hP hx hxy)

theorem root_mem {P A B φ : ℝ} (hP : 0 < P) (hA : 0 < A) (hφ : φ ∈ Set.Icc A B) :
    Real.sqrt (P / φ) ∈ Set.Icc (Real.sqrt (P / B)) (Real.sqrt (P / A)) := by
  have hp := hA.trans_le hφ.1
  exact ⟨Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hP.le hp hφ.2),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hP.le hA hφ.1)⟩

theorem profile_mem {P A B t : ℝ} (hP : 0 < P) (hA : 0 < A) (hB : 0 < B)
    (ht : t ∈ Set.Icc (Real.sqrt (P / B)) (Real.sqrt (P / A))) :
    profile P t ∈ Set.Icc A B := by
  have hu : 0 < Real.sqrt (P / B) := by positivity
  constructor
  · calc
      A = profile P (Real.sqrt (P / A)) := (profile_sqrt hP hA).symm
      _ ≤ _ := profile_anti hP (hu.trans_le ht.1) ht.2
  · calc
      _ ≤ profile P (Real.sqrt (P / B)) := profile_anti hP hu ht.1
      _ = _ := profile_sqrt hP hB

/-- Difference of inverse squares, keeping both endpoints in the interval. -/
theorem profile_bound {u v P x y : ℝ} (hP : 0 < P) (hu : 0 < u)
    (hx : x ∈ Set.Icc u v) (hy : y ∈ Set.Icc u v) :
    |profile P x - profile P y| ≤ (P * (2*v) / (u^2 * u^2)) * |x - y| := by
  have hxx : 0 < x := hu.trans_le hx.1
  have hyy : 0 < y := hu.trans_le hy.1
  have hv : 0 < v := hxx.trans_le hx.2
  have hd : profile P x - profile P y = P * (x + y) / (x^2 * y^2) * (y - x) := by
    unfold profile
    field_simp
    ring
  rw [hd, abs_mul, abs_of_pos (by positivity : 0 < P * (x + y) / (x^2 * y^2)),
    abs_sub_comm y x]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply div_le_div₀ (by positivity) _ (by positivity)
  · exact mul_le_mul (pow_le_pow_left₀ hu.le hx.1 2) (pow_le_pow_left₀ hu.le hy.1 2)
      (sq_nonneg _) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left (by linarith only [hx.2, hy.2]) hP.le

end Jammed.Population
