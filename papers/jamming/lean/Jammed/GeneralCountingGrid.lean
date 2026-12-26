import Jammed.GeneralCountingShift
import Jammed.GeneralPhysicalBox
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi

/-! # A locally finite grid for arbitrary fixed dimension

Measure coordinates in units of 2r / (d+1), where d is the dimension.
Taking integer parts is injective on the centres because d < (d+1)^2.
Two touching balls have cell indices differing by at most d+1 per axis.
-/

noncomputable section
namespace Jammed.Counting
open Finset Physical
open scoped Classical

def span (A : Type*) [Fintype A] : ℤ := Fintype.card A + 1

abbrev Offset (A : Type*) [Fintype A] := A → Set.Icc (-(span A)) (span A)

def move (A : Type*) [Fintype A] (b : Offset A) (a : A) : ℤ := (b a).val

variable {I A : Type*} [Fintype A] {r : ℝ} {x : I → A → ℝ}

def Touch (r : ℝ) (x : I → A → ℝ) (i j : I) : Prop :=
  i ≠ j ∧ DistSq x i j = (2*r)^2

theorem Touch.symm {i j : I} (h : Touch r x i j) : Touch r x j i :=
  ⟨h.1.symm, (distSq_swap x j i).trans h.2⟩

def magnify (r : ℝ) (x : I → A → ℝ) (i : I) (a : A) : ℝ :=
  ((span A : ℝ) / (2*r)) * x i a

def cells (r : ℝ) (x : I → A → ℝ) (i : I) (a : A) : ℤ := ⌊magnify r x i a⌋

private theorem magnify_sq (r : ℝ) (x : I → A → ℝ) (i j : I) :
    DistSq (magnify r x) i j = ((span A : ℝ) / (2*r))^2 * DistSq x i j := by
  simp only [DistSq, magnify, ← mul_sub, mul_pow, mul_sum]

private theorem scale_cancel (A : Type*) [Fintype A] (hr : 0 < r) :
    ((span A : ℝ) / (2*r))^2 * (2*r)^2 = (span A : ℝ)^2 := by
  rw [← mul_pow, div_mul_cancel₀ _ (mul_pos zero_lt_two hr).ne']

private theorem same_cell {a b : ℝ} (he : ⌊a⌋ = ⌊b⌋) : (a-b)^2 ≤ 1 := by
  have ha : a-b ≤ 1 := by
    have h := Int.lt_floor_add_one a
    rw [he] at h
    linarith only [h, Int.floor_le b]
  have hb : b-a ≤ 1 := by
    have h := Int.lt_floor_add_one b
    rw [← he] at h
    linarith only [h, Int.floor_le a]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- No two packing centres share a grid key. -/
theorem cells_injective (hr : 0 < r) (hx : Packing r x) : Function.Injective (cells r x) := by
  intro i j he
  by_contra hij
  have lo : (span A : ℝ)^2 ≤ DistSq (magnify r x) i j := by
    rw [magnify_sq]
    exact (scale_cancel A hr).symm.le.trans
      (mul_le_mul_of_nonneg_left (hx.pairs i j hij) (sq_nonneg _))
  have hi : DistSq (magnify r x) i j ≤ (Fintype.card A : ℝ) := by
    refine (sum_le_sum (s := univ) (g := fun _ : A => (1 : ℝ))
      (fun a _ => same_cell (congrFun he a))).trans ?_
    simp
  have hb := lo.trans hi
  simp only [span, Int.cast_add, Int.cast_natCast, Int.cast_one] at hb
  nlinarith only [hb, Nat.cast_nonneg (α := ℝ) (Fintype.card A),
    sq_nonneg (Fintype.card A : ℝ)]

private theorem touch_coord (hr : 0 < r) {i j : I} (he : Touch r x i j) (a : A) :
    cells r x i a - cells r x j a ≤ span A := by
  have hlo : 0 ≤ (span A : ℝ) := by
    simp only [span, Int.cast_add, Int.cast_natCast, Int.cast_one]
    exact add_nonneg (Nat.cast_nonneg _) zero_le_one
  have hsq : (magnify r x i a - magnify r x j a)^2 ≤ (span A : ℝ)^2 := by
    have hd : DistSq (magnify r x) i j = (span A : ℝ)^2 := by
      rw [magnify_sq, he.2, scale_cancel A hr]
    exact (single_le_sum (f := fun c => (magnify r x i c - magnify r x j c)^2)
      (fun _ _ => sq_nonneg _) (mem_univ a)).trans hd.le
  have hl : magnify r x i a ≤ magnify r x j a + (span A : ℝ) := by
    nlinarith only [hlo, hsq]
  have hfloor := Int.floor_mono hl
  rw [Int.floor_add_intCast] at hfloor
  exact sub_le_iff_le_add'.mpr hfloor

theorem cells_cover (hr : 0 < r) (x : I → A → ℝ) :
    Covers (move A) (cells r x) (Touch r x) := by
  intro i j he
  have h (a : A) : cells r x j a - cells r x i a ∈ Set.Icc (-(span A)) (span A) := by
    have h₁ := touch_coord hr he a
    have h₂ := touch_coord hr he.symm a
    exact ⟨by omega, h₂⟩
  refine ⟨fun a => ⟨_, h a⟩, ?_⟩
  funext a
  simp [move]

/-- A finite packing admits an injective accessible layout. This conclusion
places no connectivity restriction on the physical contact graph. -/
theorem exists_layout [Fintype I] [Nonempty A] (hr : 0 < r) (hx : Packing r x) (o : I) :
    ∃ k, Accessible (move A) k o ∧ Covers (move A) k (Touch r x) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have hpos : 1 ≤ span A := by unfold span; omega
  let b : Offset A := fun _ => ⟨1, by exact ⟨by omega, hpos⟩⟩
  exact (cells_cover hr x).exists_accessible (cells_injective hr hx)
    (fun _ _ h => h.symm) a (b := b) rfl o

end Jammed.Counting
