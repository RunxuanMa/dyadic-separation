import Jammed.LayersUnit
import Jammed.LayersShape

/-! # A strict competitor at the same population

We subtract a fixed lag from the vertical count and compare with the full
cap on a grid having one fewer horizontal gap. The population estimate is
uniform over the entire ratio interval, including the endpoints.
-/

noncomputable section
namespace Jammed.Layers

variable {t s w m k k' : ℕ} {q Q δ h : ℝ} {E : Fin s → Finset (Fin t)}

private lemma lag_step (C : Cap w Q) (ht : 0 < t) (hm : 64*t ≤ m)
    (hq : 1 ≤ q) (hq' : q ≤ Q) :
    gaps q m (8*t) + 5*t ≤ gaps Q (m-1) 0 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hm' : 64 * (t : ℝ) ≤ m := by exact_mod_cast hm
  have hb := (gaps_bounds C.one (m-1) 0).1
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_zero, Nat.cast_one] at hb
  have h1 : m+1 + 5*t ≤ gaps Q (m-1) 0 := by
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    nlinarith only [hb, C.lower, hm', ht']
  rw [gaps, max_add]
  apply max_le h1
  by_cases he : 8*t ≤ ⌊q*m⌋₊
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add, Nat.cast_sub he]
    push_cast
    have hf := Nat.floor_le (mul_nonneg (by linarith : 0 ≤ q) (Nat.cast_nonneg (α := ℝ) m))
    linarith only [hf, hb, ht', C.upper, mul_le_mul_of_nonneg_right hq' (Nat.cast_nonneg m)]
  omega

private lemma capacity_line (hk : k+2*t ≤ k') (hk' : k'+1 ≤ 2*(m+1)) :
    (m+1)^t * (k+1) ≤ m^t * (k'+1) := by
  have hkm : (k : ℝ) + 2*t ≤ k' := by exact_mod_cast hk
  have hkm' : (k' : ℝ) + 1 ≤ 2*(m+1 : ℝ) := by exact_mod_cast hk'
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have h₁ : (-2 : ℝ) ≤ -(1 / (m+1 : ℝ)) := by
    rw [neg_le_neg_iff, div_le_iff₀ hm]
    linarith only [Nat.cast_nonneg (α := ℝ) m]
  have h₂ : 1 - (t : ℝ)/(m+1) ≤ ((m : ℝ)/(m+1))^t := by
    have he : 1 + -(1 / (m+1 : ℝ)) = (m : ℝ)/(m+1) := by field_simp; ring
    have hs := one_add_mul_le_pow h₁ t
    rw [he, mul_neg, ← mul_div_assoc, mul_one, ← sub_eq_add_neg] at hs
    exact hs
  have h₃ : (t : ℝ)/(m+1) * (k'+1) ≤ 2*t := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hm]
    linarith only [mul_le_mul_of_nonneg_left hkm' (Nat.cast_nonneg t)]
  have h₄ : (k : ℝ)+1 ≤ ((m : ℝ)/(m+1))^t * (k'+1) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (by positivity))
    linarith only [hkm, h₃]
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hm _), mul_comm ((k : ℝ)+1)] at h₄
  exact_mod_cast h₄

theorem capacity (hs : 0 < s) (hk : k+2*t ≤ k') (hk' : k'+1 ≤ 2*(m+1)) :
    (m+1)^t * (k+1)^s ≤ m^t * (k'+1)^s := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [pow_succ', pow_succ', ← mul_assoc, ← mul_assoc]
  exact Nat.mul_le_mul (capacity_line hk hk') (Nat.pow_le_pow_left (by omega) _)

/-- The same population fits at a strictly larger radius. -/
theorem grid_interior (C : Cover E w) (B : Cap w Q) (hm : 64*t ≤ m)
    (hq : 1 ≤ q) (hq' : q ≤ Q)
    (H : Shape w m (gaps q m (8*t)) δ h) :
    Interior (t+s) ((m+1)^t * (gaps q m (8*t)+1)^s) (radius (m+δ)) := by
  have ht := C.horizontal
  have hm' : 7 ≤ m-1 := by omega
  obtain ⟨δ', h', H'⟩ := grid_shape B hm' B.one le_rfl 0
  apply interior_of_larger (unit_grid C H')
  · have hk := lag_step B ht hm hq hq'
    have hu : (gaps Q (m-1) 0 : ℝ) ≤ 2*((m-1 : ℕ) : ℝ) :=
      (gaps_le B hm' B.one le_rfl 0).trans (mul_le_mul_of_nonneg_right B.upper (Nat.cast_nonneg _))
    have hu' : gaps Q (m-1) 0 ≤ 2*(m-1) := by exact_mod_cast hu
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact capacity C.axes (by omega) (by omega)
  apply radius_decreases H'.side_nonneg
  rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  linarith only [H'.dlt, H.dpos]

end Jammed.Layers
