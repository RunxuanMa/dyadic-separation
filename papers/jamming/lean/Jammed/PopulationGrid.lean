import Jammed.PopulationCount

/-! # A translated arithmetic mesh on a closed interval

Rounding is inward at both ends. In particular, the approximant to an
endpoint lies in the prescribed interval.
-/

noncomputable section
namespace Jammed.Population
open Filter

/-- The normalized abscissa of an integer side index. -/
def point (q : ℝ) (n m : ℕ) : ℝ := ((m:ℝ) + q) / Real.sqrt n

/-- The integer points of an interval of length at least two form
a one-net in the interval, endpoints included. -/
theorem integer_window {x y : ℝ} (hx : 0 ≤ x) (hxy : x + 2 ≤ y) :
    ∃ M : Finset ℕ, (y - x) / 2 ≤ (M.card : ℝ) ∧
      (∀ m : ℕ, m ∈ M ↔ (m:ℝ) ∈ Set.Icc x y) ∧
      (∀ t ∈ Set.Icc x y, ∃ m ∈ M, |(m:ℝ) - t| ≤ 1) := by
  let M : Finset ℕ := Finset.Icc ⌈x⌉₊ ⌊y⌋₊
  have hy : 0 ≤ y := by linarith only [hx, hxy]
  have he : ∀ m : ℕ, m ∈ M ↔ (m:ℝ) ∈ Set.Icc x y := by
    intro m
    rw [Finset.mem_Icc, Set.mem_Icc, Nat.ceil_le]
    exact and_congr_right fun _ => ⟨fun h => (Nat.cast_le.mpr h).trans
      (Nat.floor_le hy), fun h => Nat.le_floor h⟩
  have hc := Nat.ceil_lt_add_one hx
  have hd := Nat.lt_floor_add_one y
  have hcy : (⌈x⌉₊:ℝ) ≤ y := by linarith only [hc, hxy]
  refine ⟨M, ?_, he, ?_⟩
  · have hcf : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 := (Nat.le_floor hcy).trans (Nat.le_succ _)
    change (y - x) / 2 ≤ ((Finset.Icc ⌈x⌉₊ ⌊y⌋₊).card : ℝ)
    rw [Nat.card_Icc, Nat.cast_sub hcf, Nat.cast_add, Nat.cast_one]
    linarith only [hd, hc, hxy]
  · intro t ht
    obtain ⟨hl, hr⟩ := Set.mem_Icc.mp ht
    have hf := Nat.floor_le (hx.trans hl)
    have htf := Nat.lt_floor_add_one t
    by_cases hm : x ≤ (⌊t⌋₊:ℝ)
    · exact ⟨⌊t⌋₊, (he _).mpr ⟨hm, hf.trans hr⟩,
        abs_sub_le_iff.mpr ⟨by linarith only [hf], by linarith only [htf]⟩⟩
    · have hc' := Nat.le_ceil x
      exact ⟨⌈x⌉₊, (he _).mpr ⟨hc', hcy⟩,
        abs_sub_le_iff.mpr ⟨by linarith only [hc, hl], by linarith only [hm, htf, hc']⟩⟩

theorem point_mem {q u v : ℝ} {n m : ℕ} (hn : 0 < Real.sqrt n) :
    point q n m ∈ Set.Icc u v ↔
      (m:ℝ) ∈ Set.Icc (u * Real.sqrt n - q) (v * Real.sqrt n - q) := by
  rw [point, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hn, div_le_iff₀ hn]
  exact ⟨fun ⟨hl, hr⟩ => ⟨by linarith only [hl], by linarith only [hr]⟩,
    fun ⟨hl, hr⟩ => ⟨by linarith only [hl], by linarith only [hr]⟩⟩

/-- A uniform net with the surface correction `q` in its abscissae. -/
theorem grid {u v : ℝ} (hu : 0 < u) (huv : u < v) (q : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∃ M : Finset ℕ, (v - u) / 2 * Real.sqrt n ≤ (M.card:ℝ) ∧
      (∀ m : ℕ, m ∈ M ↔ point q n m ∈ Set.Icc u v) ∧
      (∀ t ∈ Set.Icc u v, ∃ m ∈ M, |point q n m - t| ≤ 1 / Real.sqrt n) := by
  filter_upwards [eventually_sqrt_mul hu q, eventually_sqrt_mul (sub_pos.mpr huv) 2,
    eventually_ge_atTop 1] with n hq hw hn
  have hs : 0 < Real.sqrt n := by positivity
  obtain ⟨M, hc, he, hr⟩ := integer_window (sub_nonneg.mpr hq)
    (y := v * Real.sqrt n - q) (by linarith only [hw])
  refine ⟨M, by linarith only [hc], fun m => (he m).trans (point_mem hs).symm, ?_⟩
  intro t ht
  obtain ⟨hl, hh⟩ := Set.mem_Icc.mp ht
  obtain ⟨m, hm, hm'⟩ := hr (t * Real.sqrt n - q)
    ⟨sub_le_sub (mul_le_mul_of_nonneg_right hl hs.le) le_rfl,
     sub_le_sub (mul_le_mul_of_nonneg_right hh hs.le) le_rfl⟩
  refine ⟨m, hm, ?_⟩
  have hd : point q n m - t = ((m:ℝ) - (t * Real.sqrt n - q)) / Real.sqrt n := by
    unfold point
    field_simp
    ring
  rw [hd, abs_div, abs_of_pos hs]
  exact div_le_div_of_nonneg_right hm' hs.le

end Jammed.Population
