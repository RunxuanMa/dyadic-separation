import Jammed.VacancyUnit
import Jammed.VacancyCount
import Jammed.PopulationGrid
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The density profile and its translated arithmetic mesh -/

noncomputable section
namespace Jammed.Vacancy
open Filter

variable {d n : ℕ} {P x y a b : ℝ}

/-- The positive population scale. -/
def size (d n : ℕ) : ℝ := (n : ℝ) ^ (1 / (d : ℝ))

theorem size_pos (d : ℕ) (hn : 0 < n) : 0 < size d n :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _

theorem size_pow (hd : 0 < d) (n : ℕ) : (size d n)^d = (n:ℝ) := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  rw [size, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), one_div,
    inv_mul_cancel₀ hd', Real.rpow_one]

theorem size_unbounded (hd : 0 < d) : Tendsto (size d) atTop atTop :=
  (tendsto_rpow_atTop (by positivity : (0:ℝ) < 1/(d:ℝ))).comp tendsto_natCast_atTop_atTop

/-- With side `2u+3`, rescaling to the unit cube adds this fixed correction to `u`. -/
def shift : ℝ := (3 + Real.sqrt 2) / 2

theorem shift_lower : 2 ≤ shift := by
  have hh := Real.one_le_sqrt.mpr (by norm_num : (1:ℝ) ≤ 2)
  unfold shift
  linarith only [hh]

theorem shift_pos : 0 < shift := by linarith only [shift_lower]

def coefficient (d : ℕ) (ω : ℝ) := ω / (2 * Real.sqrt 2)^d
def abscissa (d n u : ℕ) := ((u:ℝ)+shift) / size d n
def profile (d : ℕ) (P x : ℝ) := P / x^d
def inverseProfile (d : ℕ) (P y : ℝ) := (P / y)^(1/(d:ℝ))

theorem radius_side (u : ℕ) :
    radius (side u) = 1 / (2 * Real.sqrt 2 * ((u:ℝ)+shift)) := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [radius_eq]
  have hx : 0 < (u:ℝ)+shift := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) shift_pos
  field_simp
  rw [shift, side]
  push_cast
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linarith only [he, congrArg (fun x : ℝ => x * (u:ℝ)) he,
    congrArg (fun x : ℝ => x * Real.sqrt 2) he]

theorem density_eq (hd : 0 < d) (ω : ℝ) (n u : ℕ) :
    Layers.density d n ω (radius (side u)) =
      profile d (coefficient d ω) (abscissa d n u) := by
  rw [Layers.density, radius_side, profile, coefficient, abscissa,
    div_pow, one_pow, mul_pow, div_pow, size_pow hd]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

theorem inverse_pos (d : ℕ) (hP : 0 < P) (hy : 0 < y) :
    0 < inverseProfile d P y :=
  Real.rpow_pos_of_pos (div_pos hP hy) _

theorem inverse_pow (hd : 0 < d) (hP : 0 < P) (hy : 0 < y) :
    (inverseProfile d P y)^d = P/y := by
  rw [inverseProfile, ← Real.rpow_mul_natCast (div_pos hP hy).le, one_div,
    inv_mul_cancel₀ (by positivity : (d:ℝ) ≠ 0), Real.rpow_one]

theorem inverse_anti (hd : 0 < d) (hP : 0 < P) (hx : 0 < x) (hxy : x < y) :
    inverseProfile d P y < inverseProfile d P x :=
  Real.rpow_lt_rpow (div_pos hP (hx.trans hxy)).le
    (div_lt_div_of_pos_left hP hx hxy) (by positivity)

theorem inverse_mem (d : ℕ) (hP : 0 < P) (ha : 0 < a) (hx : x ∈ Set.Icc a b) :
    inverseProfile d P x ∈ Set.Icc (inverseProfile d P b) (inverseProfile d P a) := by
  have hx' := ha.trans_le hx.1
  exact ⟨Real.rpow_le_rpow (div_pos hP (hx'.trans_le hx.2)).le
    (div_le_div_of_nonneg_left hP.le hx' hx.2) (by positivity),
    Real.rpow_le_rpow (div_pos hP hx').le (div_le_div_of_nonneg_left hP.le ha hx.1)
      (by positivity)⟩

theorem inverse_eq (hd : 0 < d) (hP : 0 < P) (hy : 0 < y) :
    profile d P (inverseProfile d P y) = y := by
  rw [profile, inverse_pow hd hP hy, div_div_cancel₀ hP.ne']

theorem profile_mem (hd : 0 < d) (hP : 0 < P) (ha : 0 < a) (hb : 0 < b)
    (hx : x ∈ Set.Icc (inverseProfile d P b) (inverseProfile d P a)) :
    profile d P x ∈ Set.Icc a b := by
  have hu := inverse_pos d hP hb
  have hx' := hu.trans_le hx.1
  constructor
  · rw [← inverse_eq hd hP ha]
    exact div_le_div_of_nonneg_left hP.le (pow_pos hx' _) (pow_le_pow_left₀ hx'.le hx.2 d)
  rw [← inverse_eq hd hP hb]
  exact div_le_div_of_nonneg_left hP.le (pow_pos hu _) (pow_le_pow_left₀ hu.le hx.1 d)

/-- An algebraic Lipschitz estimate on the normalized positive interval. -/
theorem power_gap (d : ℕ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxb : x ≤ b) (hyb : y ≤ b) :
    |x^d - y^d| ≤ |x-y| * d * b^(d-1) := by
  apply (abs_pow_sub_pow_le x y d).trans
  rw [abs_of_nonneg hx, abs_of_nonneg hy]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (hx.trans (le_max_left _ _)) (max_le hxb hyb) _) (by positivity)

def error (d : ℕ) (P a b : ℝ) := P * d * b^(d-1) / (a^d*a^d)

theorem profile_gap (d : ℕ) (hP : 0 < P) (ha : 0 < a)
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    |profile d P x - profile d P y| ≤ error d P a b * |x-y| := by
  have hx' := ha.trans_le hx.1
  have hy' := ha.trans_le hy.1
  have hb := hx'.trans_le hx.2
  have he : profile d P x - profile d P y = P*(y^d-x^d) / (x^d*y^d) := by
    unfold profile
    field_simp
  rw [he, abs_div, abs_mul, abs_of_pos hP, abs_of_pos (by positivity : 0 < x^d*y^d),
    abs_sub_comm (y^d), error, div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) _ (by positivity)
  · exact mul_le_mul (pow_le_pow_left₀ ha.le hx.1 d) (pow_le_pow_left₀ ha.le hy.1 d)
      (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left (power_gap d hx'.le hy'.le hx.2 hy.2) hP.le).trans
  exact le_of_eq (by ring)

/-- Integer abscissae cover a fixed interval with mesh `1 / size d n`. -/
theorem grid (hd : 0 < d) (ha : 0 < a) (hab : a < b) :
    ∀ᶠ n : ℕ in atTop, ∃ M : Finset ℕ, (b-a)/2 * size d n ≤ (M.card:ℝ) ∧
      (∀ u : ℕ, u ∈ M ↔ abscissa d n u ∈ Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, ∃ u ∈ M, |abscissa d n u - t| ≤ 1 / size d n) := by
  have h := size_unbounded hd
  filter_upwards [(h.const_mul_atTop ha).eventually (eventually_ge_atTop shift),
    (h.const_mul_atTop (sub_pos.mpr hab)).eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with n hlo hw hn
  have hs := size_pos d hn
  obtain ⟨M, hcard, hmem, hnet⟩ := Population.integer_window (y := b * size d n - shift)
    (sub_nonneg.mpr hlo) (by linarith only [hw])
  refine ⟨M, by linarith only [hcard], ?_, ?_⟩
  · intro u
    rw [hmem, abscissa, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hs, div_le_iff₀ hs]
    constructor <;> intro hu <;> constructor <;> linarith only [hu.1, hu.2]
  intro t ht
  obtain ⟨u, hu, he⟩ := hnet (t * size d n - shift)
    ⟨sub_le_sub (mul_le_mul_of_nonneg_right ht.1 hs.le) le_rfl,
      sub_le_sub (mul_le_mul_of_nonneg_right ht.2 hs.le) le_rfl⟩
  refine ⟨u, hu, ?_⟩
  have hh : abscissa d n u - t = ((u:ℝ) - (t*size d n - shift)) / size d n := by
    unfold abscissa
    field_simp
    ring
  rw [hh, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right he hs.le

end Jammed.Vacancy
