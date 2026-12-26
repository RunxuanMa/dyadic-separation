import Jammed.LayersUnit
import Jammed.LayersShape

/-! # A uniform error bound for the packing fraction

The dimensional constant `ω` denotes the volume of the unit ball. The
estimate is algebraic and holds for every nonnegative value of the constant.
-/

noncomputable section
namespace Jammed.Layers

variable {t s w m k lag : ℕ} {δ h q Q ω : ℝ}

/-- Volume fraction for `n` balls of radius `r`, given unit ball volume `ω`. -/
def density (d n : ℕ) (ω r : ℝ) : ℝ := n * ω * r^d

private lemma product_error {x y a b ε : ℝ} (t s : ℕ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hx' : |x-a| ≤ ε) (hy' : |y-b| ≤ ε) :
    |x^t*y^s - a^t*b^s| ≤ (t+(s:ℝ))*ε := by
  have hp {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) (he : |u-v| ≤ ε) (n : ℕ) :
      |u^n - v^n| ≤ ε * n := by
    apply (abs_pow_sub_pow_le u v n).trans
    have hmax : 0 ≤ max |u| |v| := (abs_nonneg _).trans (le_max_left _ _)
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (pow_le_one₀ hmax (max_le hu hv))).trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))
  apply (abs_sub_le _ (a^t*y^s) _).trans
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_pow, abs_pow]
  have h₁ := (mul_le_of_le_one_right (abs_nonneg (x^t-a^t))
    (pow_le_one₀ (n := s) (abs_nonneg _) hy)).trans (hp hx ha hx' t)
  have h₂ := (mul_le_of_le_one_left (abs_nonneg (y^s-b^s))
    (pow_le_one₀ (n := t) (abs_nonneg _) ha)).trans (hp hy hb hy' s)
  linarith only [h₁, h₂]

private lemma factor_bound (H : Shape w m k δ h) {z : ℝ}
    (hz : 0 ≤ z) (hu : z ≤ 2*m+1) :
    |z * radius (m+δ)| ≤ 1 := by
  rw [abs_of_nonneg (mul_nonneg hz (radius_pos H.side_nonneg).le), radius,
    ← mul_div_assoc, mul_one]
  have hd : 0 < 2*((m:ℝ)+δ+1) := by linarith [H.side_nonneg]
  exact (div_le_one hd).mpr (by linarith [H.dpos])

private lemma factor_diff (H : Shape w m k δ h) {z a e : ℝ}
    (he : |z - a*((m:ℝ)+δ+1)| ≤ e) :
    |z * radius (m+δ) - a/2| ≤ e * radius (m+δ) := by
  have hp := radius_pos H.side_nonneg
  have hh : ((m:ℝ)+δ+1) * radius (m+δ) = 1/2 := by
    have hn : (m:ℝ)+δ+1 ≠ 0 := by linarith [H.side_nonneg]
    unfold radius
    field_simp
  have hid : z * radius (m+δ) - a/2 = (z - a*((m:ℝ)+δ+1))*radius (m+δ) := by
    rw [sub_mul, mul_assoc a, hh]
    ring
  rw [hid, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_right he hp.le

/-- Explicit estimate, valid also when the limiting ratio is an endpoint. -/
theorem density_error (t s : ℕ) (B : Cap w Q) (hm : 7 ≤ m) (hq : 1 ≤ q)
    (hq' : q ≤ Q) (H : Shape w m (gaps q m lag) δ h) (hω : 0 ≤ ω) :
    |density (t+s) ((m+1)^t * (gaps q m lag+1)^s) ω (radius (m+δ)) -
      ω / 2^(t+s) * q^s| ≤ ω * (t+(s:ℝ)) * (lag+3) * radius (m+δ) := by
  have hu : q ≤ 2 := hq'.trans B.upper
  have hk : (gaps q m lag : ℝ) ≤ 2*m :=
    (gaps_le B hm hq hq' lag).trans (mul_le_mul_of_nonneg_right B.upper (Nat.cast_nonneg _))
  have hk' := gaps_bounds hq m lag
  have hx : |((m:ℝ)+1) * radius (m+δ) - 1/2| ≤ (lag+3) * radius (m+δ) := by
    apply factor_diff H
    rw [abs_le]
    constructor <;> linarith only [H.dlt, H.dpos, Nat.cast_nonneg (α := ℝ) lag]
  have hy : |((gaps q m lag : ℝ)+1) * radius (m+δ) - q/2| ≤ (lag+3) * radius (m+δ) := by
    apply factor_diff H
    rw [abs_le]
    have hd : 0 ≤ q * δ := mul_nonneg (by linarith) H.dpos.le
    have h₂ := mul_le_mul hu H.dlt.le H.dpos.le (by norm_num)
    constructor <;> linarith only [hd, h₂, hk'.1, hk'.2, hu, hq, Nat.cast_nonneg (α := ℝ) lag]
  have hb : |q/2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hp := product_error t s
    (factor_bound H (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    (factor_bound H (by positivity) (by linarith only [hk]))
    (by norm_num : |(1:ℝ)/2| ≤ 1) hb hx hy
  have he : density (t+s) ((m+1)^t * (gaps q m lag+1)^s) ω (radius (m+δ)) -
      ω / 2^(t+s) * q^s =
      ω * ((((m:ℝ)+1) * radius (m+δ))^t * (((gaps q m lag : ℝ)+1)*radius (m+δ))^s -
        (1/2)^t * (q/2)^s) := by
    unfold density
    push_cast
    rw [pow_add, pow_add, mul_pow, mul_pow, div_pow, div_pow]
    ring
  rw [he, abs_mul, abs_of_nonneg hω]
  apply (mul_le_mul_of_nonneg_left hp hω).trans
  exact le_of_eq (by ring)

end Jammed.Layers
