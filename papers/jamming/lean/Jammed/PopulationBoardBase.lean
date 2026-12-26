import Jammed.PopulationChecker
import Jammed.Population

/-! # Interior room and arithmetic slack at the limiting densities

The two-unit margin at each end in the side parameter pays for every
surface term. The number of compulsory full cells is linear in the
population, even if none of the optional cavities receive seven disks.
-/

noncomputable section
namespace Jammed.Population.Board
open Filter

/-- A smaller array can already accommodate this population. The current
array has room for the residue correction in either direction. -/
theorem allocate_inner {m n : ℕ} (hm : 3 ≤ m)
    (hl : 39*(m+2)^2 ≤ 2*n) (hu : n ≤ 30*(m-1-1)^2) :
    n ≤ 23*(m-1)^2 + 4*(m-1) + 7*(m-1-1)^2 ∧ n ≤ 60*F m ∧
    ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ H m ∧ base m + 4*a + 7*b = n := by
  have hmono := Nat.pow_le_pow_left (Nat.sub_le (m-1) 1) 2
  have hstrict := Nat.pow_lt_pow_left (show m-1 < m by omega) (by decide : 2 ≠ 0)
  have hbase := base_bound (show 2 ≤ m by omega)
  have hfull := half_full (show 2 ≤ m by omega)
  have hcap := total_capacity m
  have hsquare : (m+2)^2 = m^2 + 4*m + 4 := by ring
  obtain ⟨a,b,ha,hh,he,_⟩ :=
    allocate (D := n - base m) (H := H m) (by omega) (by omega)
  exact ⟨by omega, by omega, a,b,ha,hh, by omega⟩

/-- Passage from normalized coordinates to the two integer slack bounds. -/
theorem allocate_window {m n : ℕ} {u v : ℝ}
    (hn : 0 < n) (hu : 0 < u) (hu2 : 1 ≤ 30*u^2) (hv2 : 39*v^2 ≤ 2)
    (hl : u*Real.sqrt n + 2 ≤ (m:ℝ)) (hr : (m:ℝ) + 2 ≤ v*Real.sqrt n) :
    3 ≤ m ∧ n ≤ 23*(m-1)^2 + 4*(m-1) + 7*(m-1-1)^2 ∧
    (1/60:ℝ)*n ≤ F m ∧ ∃ a b : ℕ, a ≤ 6 ∧ a + b ≤ H m ∧ base m + 4*a + 7*b = n := by
  have hs : 0 < Real.sqrt n := by positivity
  have hm : 3 ≤ m := by
    have h : 2 < m := by
      exact_mod_cast show (2:ℝ) < m by linarith only [hl, mul_pos hu hs]
    omega
  have hn₁ : n ≤ 30*(m-1-1)^2 := by
    have hsq := pow_le_pow_left₀ (mul_pos hu hs).le
      (show u * Real.sqrt n ≤ (m:ℝ) - 1 - 1 by linarith only [hl]) 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    have h : (n:ℝ) ≤ 30 * ((m - 1 - 1 : ℕ):ℝ)^2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      linarith only [hsq, mul_le_mul_of_nonneg_right hu2 (Nat.cast_nonneg n)]
    exact_mod_cast h
  have hn₂ : 39*(m+2)^2 ≤ 2*n := by
    have hsq := pow_le_pow_left₀ (by positivity) hr 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    exact_mod_cast show 39*((m:ℝ)+2)^2 ≤ 2*n by
      linarith only [hsq, mul_le_mul_of_nonneg_right hv2 (Nat.cast_nonneg n)]
  obtain ⟨hroom,hf,hfill⟩ := allocate_inner hm hn₂ hn₁
  have hf' : (n:ℝ) ≤ 60*(F m:ℝ) := by exact_mod_cast hf
  exact ⟨hm,hroom,by linarith only [hf'],hfill⟩

private theorem clamp {x y z r : ℝ} (hxy : x ≤ y) (hr : 0 ≤ r)
    (hl : x - r ≤ z) (hu : z ≤ y + r) :
    ∃ w ∈ Set.Icc x y, |w-z| ≤ r := by
  by_cases hx : z < x
  · exact ⟨x,⟨le_rfl,hxy⟩,abs_sub_le_iff.mpr
      ⟨by linarith only [hl],by linarith only [hx,hr]⟩⟩
  by_cases hy : y < z
  · exact ⟨y,⟨hxy,le_rfl⟩,abs_sub_le_iff.mpr
      ⟨by linarith only [hy,hr],by linarith only [hu]⟩⟩
  exact ⟨z,⟨le_of_not_gt hx,le_of_not_gt hy⟩,by simpa using hr⟩

/-- Trim before rounding. Every target in the untrimmed interval is still
within a bounded number of mesh steps of the selected indices. -/
theorem trimmed_grid {u v q : ℝ} (hu : 0 < u) (huv : u < v) (hq : 0 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∃ M : Finset ℕ, (v-u)/4 * Real.sqrt n ≤ (M.card : ℝ) ∧
      (∀ m ∈ M, u*Real.sqrt n + 2 ≤ (m:ℝ) ∧ (m:ℝ) + 2 ≤ v*Real.sqrt n ∧
        point q n m ∈ Set.Icc u v) ∧
      (∀ t ∈ Set.Icc u v, ∃ m ∈ M, |point q n m - t| ≤ (3+q) / Real.sqrt n) := by
  filter_upwards [eventually_sqrt_mul (sub_pos.mpr huv) (8+2*q), eventually_ge_atTop 1]
    with n hw hn
  have hs : 0 < Real.sqrt n := by positivity
  let x := u*Real.sqrt n + 2
  let y := v*Real.sqrt n - (2+q)
  have hx : 0 ≤ x := by unfold x; positivity
  have hxy : x + 2 ≤ y := by unfold x y; linarith only [hw,hq]
  obtain ⟨M,hcard,hm,hcov⟩ := integer_window hx hxy
  refine ⟨M,?_,?_,?_⟩
  · unfold x y at hcard
    linarith only [hcard,hw]
  · intro m hmem
    obtain ⟨hl,hr⟩ := Set.mem_Icc.mp ((hm m).mp hmem)
    unfold x at hl
    unfold y at hr
    exact ⟨hl,by linarith only [hr,hq],(point_mem hs).mpr
      ⟨by linarith only [hl,hq],by linarith only [hr]⟩⟩
  · intro t ht
    have h₁ := mul_le_mul_of_nonneg_right ht.1 hs.le
    have h₂ := mul_le_mul_of_nonneg_right ht.2 hs.le
    obtain ⟨w,hw',hd⟩ := clamp (x := x) (y := y) (r := 2+q) (z := t * Real.sqrt n - q)
      (by linarith only [hxy]) (by positivity) (by unfold x; linarith only [h₁])
      (by unfold y; linarith only [h₂,hq])
    obtain ⟨m,hmem,hd'⟩ := hcov w hw'
    refine ⟨m,hmem,?_⟩
    have he : point q n m - t = ((m:ℝ) - (t * Real.sqrt n - q)) / Real.sqrt n := by
      unfold point
      field_simp
      ring
    rw [he, abs_div, abs_of_pos hs]
    apply div_le_div_of_nonneg_right _ hs.le
    calc
      _ ≤ |(m:ℝ) - w| + |w - (t * Real.sqrt n - q)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [hd,hd']

end Jammed.Population.Board
