import Jammed.TileSides

/-! # Cancellation of the inner boundary terms -/

noncomputable section
namespace Jammed.Plane
open Finset

abbrev Array2 := ℕ → ℕ → Field

structure Seams (x : Array2) : Prop where
  horiz : ∀ i j, MatchX (x i j) (x (i+1) j)
  vert : ∀ i j, MatchY (x i j) (x i (j+1))

structure Walls (m : ℕ) (x : Array2) : Prop where
  west : ∀ j < m, 0 ≤ (x 0 j 0).1 ∧ 0 ≤ (x 0 j 18).1
  east : ∀ j < m, (x m j 0).1 ≤ 0 ∧ (x m j 18).1 ≤ 0
  south : ∀ i < m, 0 ≤ (x i 0 3).2 ∧ 0 ≤ (x i 0 5).2
  north : ∀ i < m, (x i m 3).2 ≤ 0 ∧ (x i m 5).2 ≤ 0

variable {m : ℕ} {x : Array2}

theorem Seams.telescope (s : Seams x) (m : ℕ) (j : ℕ) :
    ∑ i ∈ range m, width (x i j) = left (x m j) - left (x 0 j) := by
  calc
    _ = ∑ i ∈ range m, (left (x (i+1) j) - left (x i j)) := by
      apply sum_congr rfl
      intro i _
      rw [width,(s.horiz i j).eq]
    _ = _ := sum_range_sub (fun i => left (x i j)) m

theorem Seams.total (s : Seams x) (m : ℕ) :
    ∑ j ∈ range m, ∑ i ∈ range m, flux (x i j) =
      (∑ j ∈ range m, (left (x m j) - left (x 0 j))) +
      (∑ i ∈ range m, (bottom (x i m) - bottom (x i 0))) := by
  have hs : ∀ i j, flux (x i j) =
      width (x i j) + (bottom (x i (j+1)) - bottom (x i j)) := by
    intro i j
    rw [← (s.vert i j).eq]
    rfl
  simp only [hs,sum_add_distrib,s.telescope]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_range_sub (fun j => bottom (x i j)) m

theorem cancel (s : Seams x) (w : Walls m x) (hm : 0 < m)
    (h : ∀ i < m, ∀ j < m, 0 ≤ flux (x i j)) :
    (∀ i < m, ∀ j < m, flux (x i j) = 0) ∧ BasePin (x 0 0) ∧
      left (x m 0) = left (x 0 0) := by
  have hp (j) (hj : j ∈ range m) (i) (hi : i ∈ range m) : 0 ≤ flux (x i j) :=
    h _ (mem_range.mp hi) _ (mem_range.mp hj)
  have hh (j) (hj : j ∈ range m) : 0 ≤ ∑ i ∈ range m, flux (x i j) :=
    sum_nonneg (hp j hj)
  have hf := sum_nonneg hh
  have ha (j) (hj : j ∈ range m) : left (x m j) - left (x 0 j) ≤ 0 := by
    have h₁ := w.west _ (mem_range.mp hj)
    have h₂ := w.east _ (mem_range.mp hj)
    unfold left
    linarith
  have hb (i) (hi : i ∈ range m) : bottom (x i m) - bottom (x i 0) ≤ 0 := by
    have h₁ := w.south _ (mem_range.mp hi)
    have h₂ := w.north _ (mem_range.mp hi)
    unfold bottom
    linarith
  have hA := sum_nonpos ha
  have hB := sum_nonpos hb
  have ht := s.total m
  have ex := (sum_eq_zero_iff_of_nonpos ha).mp (by linarith only [hf,hA,hB,ht])
    0 (mem_range.mpr hm)
  have ey := (sum_eq_zero_iff_of_nonpos hb).mp (by linarith only [hf,hA,hB,ht])
    0 (mem_range.mpr hm)
  refine ⟨?_,?_,sub_eq_zero.mp ex⟩
  · intro i hi j hj
    have ef := (sum_eq_zero_iff_of_nonneg hh).mp (by linarith only [hf,hA,hB,ht])
      j (mem_range.mpr hj)
    exact (sum_eq_zero_iff_of_nonneg (hp _ (mem_range.mpr hj))).mp ef i (mem_range.mpr hi)
  · unfold left at ex
    unfold bottom at ey
    have hw := w.west 0 hm
    have he := w.east 0 hm
    have hs := w.south 0 hm
    have hn := w.north 0 hm
    exact ⟨by linarith, by linarith, by linarith⟩

/-- The occupied bottom row has one common width rate. -/
theorem first_row (s : Seams x) (hm : 0 < m)
    (h : ∀ i < m, Full (x i 0)) (hp : BasePin (x 0 0))
    (he : left (x m 0) = left (x 0 0)) : ∀ i < m, Frozen (x i 0) := by
  have hw (i : ℕ) (hi : i < m) : width (x i 0) = width (x 0 0) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hi' := Nat.lt_of_succ_lt hi
      exact ((s.horiz i 0).sync (h _ hi') (h _ hi)).symm.trans (ih hi')
  have hs := s.telescope m 0
  rw [he,sub_self, sum_congr (s₁ := range m) (s₂ := range m) rfl
    (g := fun _ => width (x 0 0)) (fun i hi => hw i (mem_range.mp hi)), sum_const,
    card_range, nsmul_eq_mul] at hs
  have hz := (mul_eq_zero.mp hs).resolve_left (Nat.cast_ne_zero.mpr hm.ne')
  intro i hi
  induction i with
  | zero => exact (h 0 hm).first hz hp
  | succ i ih =>
    have hu := ih (Nat.lt_of_succ_lt hi)
    exact (h _ hi).west ((s.horiz i 0).1.symm.trans (hu 8 (by decide)))
      ((s.horiz i 0).2.symm.trans (hu 10 (by decide)))

end Jammed.Plane
