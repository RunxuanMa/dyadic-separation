import Jammed.LayersPacking
import Mathlib.Order.Fin.Basic

/-! # Full first-order rigidity through coordinate chains

The proof uses only horizontal unit edges, a single layer edge at each
consecutive pair, and the outer walls. Extra contacts give extra constraints.
-/

noncomputable section
namespace Jammed.Layers
open Finset

variable {t s w m k : ℕ} {δ h : ℝ} {E : Fin s → Finset (Fin t)}
  {v : Site t s m k → Axis t s → ℝ}

private abbrev Feasible (E : Fin s → Finset (Fin t)) (δ h : ℝ)
    (v : Site t s m k → Axis t s → ℝ) :=
  Motion 0 (m + δ) 1 (grid E δ h) v

/-- Horizontal nearest neighbours differ by a positive unit vector. -/
theorem horizontal_contact (E : Fin s → Finset (Fin t)) (δ h : ℝ)
    (I : Block t m) (J : Block s k) (a : Fin t) (i : Fin m) :
    sqDist (grid E δ h (upper I a i, J)) (grid E δ h (lower I a i, J)) = 1^2 := by
  rw [sqDist, Fintype.sum_sum_type]
  simp [grid, add_sub_add_right_eq_sub, unit_step, ite_pow]

private lemma horizontal_mono (hv : Feasible E δ h v) (I : Block t m) (J : Block s k)
    (a : Fin t) : Monotone (fun i => v (Function.update I a i, J) (.inl a)) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  have he := hv.edge _ _ (horizontal_contact E δ h I J a i)
  rw [Fintype.sum_sum_type] at he
  simpa [grid, add_sub_add_right_eq_sub, unit_step, ite_mul] using he

/-- Horizontal velocities point away from the wall hit by their chain. -/
private lemma horizontal_sign (hv : Feasible E δ h v) (I : Block t m) (J : Block s k)
    (a : Fin t) :
    (phase E J a % 2 = 0 → 0 ≤ v (I,J) (.inl a)) ∧
    (phase E J a % 2 ≠ 0 → v (I,J) (.inl a) ≤ 0) := by
  have hm := horizontal_mono hv I J a
  constructor
  · intro he
    have hu := hm (Fin.zero_le (I a))
    simp only [Function.update_eq_self] at hu
    apply le_trans _ hu
    apply hv.lo
    simp [grid, off, he]
  intro he
  have hl := hm (Fin.le_last (I a))
  simp only [Function.update_eq_self] at hl
  apply le_trans hl
  apply hv.hi
  simp [grid, off, he]

/-- The same horizontal index in consecutive layers is always in contact. -/
theorem vertical_contact (C : Cover E w) (H : Shape w m k δ h)
    (I : Block t m) (J : Block s k) (b : Fin s) (j : Fin k) :
    sqDist (grid E δ h (I, upper J b j)) (grid E δ h (I, lower J b j)) = 1^2 := by
  rw [sqDist, Fintype.sum_sum_type]
  simp [grid, add_sub_add_left_eq_sub, off_sq, changed_edge, ← sub_mul, unit_step,
    ite_mul, ite_pow, sum_ite_mem, C.weight, H.unit]

private def term (E : Fin s → Finset (Fin t)) (δ : ℝ) (v : Site t s m k → Axis t s → ℝ)
    (I : Block t m) (J K : Block s k) (a : Fin t) : ℝ :=
  (off E δ J a - off E δ K a) * (v (I,J) (.inl a) - v (I,K) (.inl a))

private lemma term_nonpos (H : Shape w m k δ h) (hv : Feasible E δ h v)
    (I : Block t m) (J K : Block s k) (a : Fin t) : term E δ v I J K a ≤ 0 := by
  have hj := horizontal_sign hv I J a
  have hk := horizontal_sign hv I K a
  unfold term off
  split_ifs with e f f
  · simp
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr H.dpos.le)
      (sub_nonneg.mpr ((hk.2 f).trans (hj.1 e)))
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr H.dpos.le)
      (sub_nonpos.mpr ((hj.2 e).trans (hk.1 f)))
  simp

private lemma term_eq (H : Shape w m k δ h) (hv : Feasible E δ h v)
    (I : Block t m) (J K : Block s k) (a : Fin t) (ha : a ∈ swing E (changed J K))
    (he : term E δ v I J K a = 0) :
    v (I,J) (.inl a) = 0 ∧ v (I,K) (.inl a) = 0 := by
  have hn : off E δ J a - off E δ K a ≠ 0 := by
    have hh := off_sq E δ J K a
    rw [if_pos ha] at hh
    intro hz
    rw [hz] at hh
    nlinarith only [H.dpos, hh]
  have hvel := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hn)
  have hne := (switch_iff E J K a).mp ha
  have hj := horizontal_sign hv I J a
  have hk := horizontal_sign hv I K a
  by_cases e : phase E J a % 2 = 0
  · have f : phase E K a % 2 ≠ 0 := by omega
    constructor <;> linarith only [hvel, hj.1 e, hk.2 f]
  have f : phase E K a % 2 = 0 := by omega
  constructor <;> linarith only [hvel, hj.2 e, hk.1 f]

/-- Along a vertical chain the speed in the chain direction is monotone.
If the speeds agree on one edge, every toggled horizontal speed vanishes
at both ends of that edge. -/
private lemma chain_edge (C : Cover E w) (H : Shape w m k δ h)
    (hv : Feasible E δ h v) (I : Block t m) (J : Block s k) (b : Fin s) (j : Fin k) :
    v (I,lower J b j) (.inr b) ≤ v (I,upper J b j) (.inr b) ∧
    (v (I,lower J b j) (.inr b) = v (I,upper J b j) (.inr b) →
      ∀ a ∈ E b, v (I,upper J b j) (.inl a) = 0 ∧ v (I,lower J b j) (.inl a) = 0) := by
  have he := hv.edge _ _ (vertical_contact C H I J b j)
  rw [Fintype.sum_sum_type] at he
  have hs : 0 ≤ ∑ a, term E δ v I (upper J b j) (lower J b j) a +
      h*(v (I,upper J b j) (.inr b) - v (I,lower J b j) (.inr b)) := by
    simpa [term, grid, add_sub_add_left_eq_sub, ← sub_mul, unit_step, ite_mul] using he
  have hn : ∀ a ∈ (univ : Finset (Fin t)), term E δ v I (upper J b j) (lower J b j) a ≤ 0 :=
    fun a _ => term_nonpos H hv I _ _ a
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ H.hpos
    linarith only [hs, sum_nonpos hn]
  intro hy a ha
  rw [hy, sub_self, mul_zero, add_zero] at hs
  have hz := le_antisymm (sum_nonpos hn) hs
  apply term_eq H hv I _ _ a _ ((sum_eq_zero_iff_of_nonpos hn).mp hz a (mem_univ _))
  rwa [changed_edge, swing_singleton]

private lemma vertical_zero (C : Cover E w) (H : Shape w m k δ h)
    (hv : Feasible E δ h v) (I : Block t m) (J : Block s k) (b : Fin s) :
    v (I,J) (.inr b) = 0 := by
  have hm : Monotone (fun j => v (I, Function.update J b j) (.inr b)) :=
    Fin.monotone_iff_le_succ.mpr fun j => (chain_edge C H hv I J b j).1
  have hlo := hm (Fin.zero_le (J b))
  have hhi := hm (Fin.le_last (J b))
  simp only [Function.update_eq_self] at hlo hhi
  apply le_antisymm
  · apply hhi.trans
    apply hv.hi
    simp [grid, H.fit]
  apply le_trans _ hlo
  apply hv.lo
  simp [grid]

private lemma horizontal_zero (C : Cover E w) (H : Shape w m k δ h)
    (hv : Feasible E δ h v) (I : Block t m) (J : Block s k) (a : Fin t) :
    v (I,J) (.inl a) = 0 := by
  obtain ⟨b, hb⟩ := C.covers a
  have hz (j : Fin k) := (chain_edge C H hv I J b j).2
    ((vertical_zero C H hv I _ b).trans (vertical_zero C H hv I _ b).symm) a hb
  by_cases he : (J b).val < k
  · have hh := (hz ⟨(J b).val, he⟩).2
    change v (I, Function.update J b (J b)) (.inl a) = 0 at hh
    rwa [Function.update_eq_self] at hh
  have hk := H.kpos
  let j : Fin k := ⟨k - 1, by omega⟩
  have hj : j.succ = J b := Fin.ext (by simp [j]; omega)
  have hh := (hz j).1
  rwa [upper, hj, Function.update_eq_self] at hh

/-- No site can move, even if every other site is allowed to move with it. -/
theorem grid_rigid (C : Cover E w) (H : Shape w m k δ h) :
    Rigid 0 (m + δ) 1 (grid (m := m) (k := k) E δ h) := by
  intro v hv
  funext p c
  obtain ⟨I,J⟩ := p
  rcases c with a | b
  · exact horizontal_zero C H hv I J a
  exact vertical_zero C H hv I J b

end Jammed.Layers
