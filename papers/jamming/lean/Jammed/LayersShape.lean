import Jammed.LayersBasic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Exact fitting and integer choices for the grid

The ratio cap is `2/√3`, `√2`, or `2`, according as one, two, or at
least three horizontal coordinates toggle in a vertical step. A bounded
integer lag in the number of vertical gaps lets us keep the realised
radius strictly below the global packing radius, even at limiting endpoints.
-/

noncomputable section
namespace Jammed.Layers

variable {w m k : ℕ} {q Q : ℝ}

/-- A sufficient upper bound on the vertical to horizontal aspect ratio. -/
structure Cap (w : ℕ) (Q : ℝ) : Prop where
  lower : 8 / 7 ≤ Q
  upper : Q ≤ 2
  bound : (4 - (w : ℝ)) * Q^2 ≤ 4

lemma Cap.one (C : Cap w Q) : 1 ≤ Q := by linarith [C.lower]

theorem cap_one : Cap 1 (2 / Real.sqrt 3) := by
  have hp : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith
  · rw [div_le_iff₀ hp]
    nlinarith
  · rw [div_pow, he]
    norm_num

theorem cap_two : Cap 2 (Real.sqrt 2) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg 2
  constructor <;> norm_num <;> nlinarith

theorem cap_many (hw : 3 ≤ w) : Cap w 2 := by
  have hw' : (3 : ℝ) ≤ w := by exact_mod_cast hw
  constructor <;> norm_num
  linarith

/-- Caps may be decreased as far as `8/7`. -/
theorem Cap.mono (C : Cap w Q) (hq : 8 / 7 ≤ q) (h : q ≤ Q) : Cap w q := by
  refine ⟨hq, h.trans C.upper, ?_⟩
  rcases le_total 0 (4 - (w : ℝ)) with hw | hw
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h 2) hw).trans C.bound
  exact (mul_nonpos_of_nonpos_of_nonneg hw (sq_nonneg q)).trans (by norm_num)

theorem cap_baseline (hw : 1 ≤ w) : Cap w (2 / Real.sqrt 3) := by
  refine ⟨cap_one.lower, cap_one.upper, ?_⟩
  apply le_trans _ cap_one.bound
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact sub_le_sub_left (Nat.cast_le.mpr hw) _

/-- The open interval for the actual shift persists at the closed ratio cap. -/
theorem shape_exists (C : Cap w Q) (hm : 1 ≤ m) (hmk : m < k) (hkq : (k : ℝ) ≤ Q*m) :
    ∃ δ h : ℝ, Shape w m k δ h := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hk : (0 : ℝ) < k := by linarith
  have hk' : (k : ℝ) ≤ 2*m :=
    hkq.trans (mul_le_mul_of_nonneg_right C.upper (Nat.cast_nonneg _))
  have hb : (4 - (w : ℝ)) * (k : ℝ)^2 ≤ 4 * (m : ℝ)^2 := by
    rcases le_total 0 (4 - (w : ℝ)) with hw | hw
    · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le hkq 2) hw).trans
      rw [mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right C.bound (sq_nonneg _)
    exact (mul_nonpos_of_nonpos_of_nonneg hw (sq_nonneg _)).trans (by positivity)
  let f (x : ℝ) := (w : ℝ) * ((k : ℝ) * x)^2 + ((m : ℝ) + x)^2
  have hf : Continuous f :=
    (continuous_const.mul ((continuous_const.mul continuous_id').pow 2)).add
      ((continuous_const.add continuous_id').pow 2)
  have h₀ : f 0 < (k : ℝ)^2 := by
    unfold f
    nlinarith only [hm', hmk']
  have h₁ : (k : ℝ)^2 < f (1 / 2) := by
    unfold f
    linarith only [hm', hb]
  obtain ⟨δ, hd, he⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hf.continuousOn (show (k : ℝ)^2 ∈ Set.Icc (f 0) (f (1 / 2)) from ⟨h₀.le, h₁.le⟩)
  have hd' : 0 < δ := hd.1.lt_of_ne fun hz => h₀.ne (hz.symm ▸ he)
  have hdu : δ < 1 / 2 := hd.2.lt_of_ne fun hz => h₁.ne (hz ▸ he.symm)
  let h := ((m : ℝ) + δ) / k
  have hfit : (m : ℝ) + δ = k * h := (mul_div_cancel₀ _ hk.ne').symm
  have hpitch : 1 / 2 < h := (lt_div_iff₀ hk).mpr (by linarith)
  refine ⟨δ, h, hm, by omega, hd', hdu, hpitch, ?_, hfit⟩
  change (w : ℝ) * ((k : ℝ)*δ)^2 + ((m : ℝ) + δ)^2 = (k : ℝ)^2 at he
  rw [hfit] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 hk.ne')
  linarith only [he]

/-- Vertical gaps. The first branch guarantees a positive shift even at `q = 1`. -/
def gaps (q : ℝ) (m lag : ℕ) : ℕ := max (m + 1) (⌊q * m⌋₊ - lag)

lemma lt_gaps (q : ℝ) (m lag : ℕ) : m < gaps q m lag :=
  Nat.succ_le_iff.mp (le_max_left (m + 1) (⌊q * m⌋₊ - lag))

lemma gaps_le (C : Cap w Q) (hm : 7 ≤ m) (hq : 1 ≤ q) (hq' : q ≤ Q) (lag : ℕ) :
    (gaps q m lag : ℝ) ≤ Q*m := by
  have hm' : (7 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 ≤ q*m := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [gaps, Nat.cast_max]
  apply max_le
  · push_cast
    nlinarith only [C.lower, hm']
  apply le_trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  exact (Nat.floor_le hpos).trans (mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg _))

theorem grid_shape (C : Cap w Q) (hm : 7 ≤ m) (hq : 1 ≤ q) (hq' : q ≤ Q) (lag : ℕ) :
    ∃ δ h : ℝ, Shape w m (gaps q m lag) δ h :=
  shape_exists C (by omega) (lt_gaps q m lag) (gaps_le C hm hq hq' lag)

theorem gaps_mono (hq : 1 ≤ q) (lag : ℕ) : Monotone (fun m => gaps q m lag) := by
  intro i j hij
  have hh : q * i ≤ q * j := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by linarith)
  exact max_le_max (Nat.add_le_add_right hij 1) (Nat.sub_le_sub_right (Nat.floor_mono hh) lag)

theorem gaps_bounds (hq : 1 ≤ q) (m lag : ℕ) :
    q*m - (lag + 1) ≤ (gaps q m lag : ℝ) ∧ (gaps q m lag : ℝ) ≤ q*m + 1 := by
  constructor
  · have hh : ⌊q*m⌋₊ ≤ gaps q m lag + lag := by unfold gaps; omega
    have hh' : (⌊q*m⌋₊ : ℝ) ≤ (gaps q m lag : ℝ) + lag := by exact_mod_cast hh
    linarith only [hh', Nat.lt_floor_add_one (q*m)]
  rw [gaps, Nat.cast_max]
  apply max_le
  · push_cast
    nlinarith only [hq, Nat.cast_nonneg (α := ℝ) m]
  apply le_trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  exact (Nat.floor_le (mul_nonneg (by linarith) (Nat.cast_nonneg _))).trans
    (by linarith)

end Jammed.Layers
