import Jammed.ExpandedSheet

/-! # A reflected period of stretched strips
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

/-- A staircase with one jump per period. Subtracting its reflection gives
an odd staircase that grows by two in each period. -/
private def stepAt (m : ℕ) (i : ℤ) : ℤ := (i + m) / (2*m)
private def riseAt (m : ℕ) (i : ℤ) : ℤ := stepAt m i - stepAt m (-i)

private theorem stepAt_shift {m : ℕ} (hm : 3 ≤ m) (i : ℤ) :
    stepAt m (i+2*m) = stepAt m i + 1 := by
  have h : (2:ℤ)*m ≠ 0 := by omega
  unfold stepAt
  rw [show i + 2*m + m = i + m + 1*(2*m) by omega]
  exact Int.add_mul_ediv_right _ _ h

private theorem riseAt_shift {m : ℕ} (hm : 3 ≤ m) (i : ℤ) :
    riseAt m (i+2*m) = riseAt m i + 2 := by
  have a := stepAt_shift hm i
  have b := stepAt_shift hm (-(i+2*m))
  rw [show -(i+2*m)+2*m = -i by omega] at b
  unfold riseAt
  omega

private theorem riseAt_mono {m : ℕ} (hm : 3 ≤ m) : Monotone (riseAt m) := by
  intro i j hij
  have h : (0:ℤ) < 2*m := by omega
  exact sub_le_sub (Int.ediv_le_ediv h (by omega : i+m ≤ j+m))
    (Int.ediv_le_ediv h (by omega : -j+m ≤ -i+m))

private theorem riseAt_mid {m : ℕ} (hm : 3 ≤ m) : riseAt m m = 1 := by
  have h : (2:ℤ)*m ≠ 0 := by omega
  unfold riseAt stepAt
  rw [show (m:ℤ)+m = 2*m by omega, Int.ediv_self h, neg_add_cancel]
  simp

private def bent (m p : ℕ) : Sheet where
  c i := i*H + riseAt m i * (p:ℝ)
  s i := (riseAt m (i+1) - riseAt m i).toNat * p

private theorem bent_edge {m p : ℕ} (hm : 3 ≤ m) (i : ℤ) :
    (bent m p).c (i+1) = (bent m p).c i + H + (bent m p).s i := by
  have h : 0 ≤ riseAt m (i+1) - riseAt m i := sub_nonneg.mpr (riseAt_mono hm (by omega))
  have h' := congrArg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h)
  push_cast at h'
  simp only [bent, Nat.cast_mul, h', Int.cast_add, Int.cast_one]
  ring

private theorem bent_sum {m p : ℕ} (hm : 3 ≤ m) (j : ℕ) :
    ((∑ i ∈ Finset.range j, (bent m p).s i : ℕ) : ℤ) = riseAt m j * p := by
  induction j with
  | zero => simp [riseAt]
  | succ j ih =>
    have h : 0 ≤ riseAt m (j+1) - riseAt m j := sub_nonneg.mpr (riseAt_mono hm (by omega))
    rw [Finset.sum_range_succ, Nat.cast_add, ih]
    simp only [bent, Nat.cast_mul, Int.toNat_of_nonneg h, Nat.cast_add, Nat.cast_one]
    ring

/-- The entire stretch may be put on the last strip in the first half period.
The formula also works for larger total stretches. -/
theorem exists_sheet (m p : ℕ) (hm : 3 ≤ m) (_hp : p ≤ m) :
    ∃ d : Sheet, d.Valid m p := by
  refine ⟨bent m p, hm, ?_, bent_edge hm, ?_, ?_, ?_, ?_⟩
  · simp [bent, riseAt]
  · intro i
    simp only [bent, riseAt, neg_neg, Int.cast_neg, Int.cast_sub]
    ring
  · simp [bent, riseAt_mid hm]
  · intro i
    simp only [bent, riseAt_shift hm, riseAt_mid hm]
    push_cast
    ring
  · have h := bent_sum (p := p) hm m
    rw [riseAt_mid hm, one_mul] at h
    exact_mod_cast h

end Jammed.Plane.Expanded.Sheet
