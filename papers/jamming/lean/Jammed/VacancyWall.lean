import Jammed.VacancySum
import Mathlib.Tactic.NormNum

/-! # Equilibrium on the intact cube

At each point the number of available signs on any axis is positive.
The signed sum of those directions is zero unless the point touches a wall.
-/

noncomputable section
namespace Jammed.Vacancy
open Finset

variable {d m : ℕ} {p : Point d} {i j : Fin d} {a b : ℤ}
  {D : Finset (Point d)} {v : Velocity d}

private def permit (m : ℕ) (p : Point d) (i : Fin d) (a : ℤ) : ℝ :=
  if 0 ≤ p i + a ∧ p i + a ≤ m then 1 else 0

private def number (m : ℕ) (p : Point d) (i : Fin d) : ℝ :=
  permit m p i 1 + permit m p i (-1)

private def pressure (m : ℕ) (v : Velocity d) (p : Point d) (i : Fin d) : ℝ :=
  (permit m p i 1 - permit m p i (-1)) * v p i

private lemma project (hp : p ∈ full d m) (hij : i ≠ j) (ha : sign a) (hb : sign b)
    (x : ℝ) :
    (if step p i j a b ∈ full d m then x else 0) =
      permit m p i a * permit m p j b * x := by
  simp only [step_mem hp hij ha hb, permit]
  split_ifs <;> first | omega | simp

private lemma load_eq (hp : p ∈ full d m) (hij : i ≠ j) (v : Velocity d) :
    outgoing m i j (load v i j) p =
      number m p j * pressure m v p i + number m p i * pressure m v p j := by
  simp only [outgoing, four, project hp hij pos_sign pos_sign, project hp hij pos_sign neg_sign,
    project hp hij neg_sign pos_sign, project hp hij neg_sign neg_sign,
    number, pressure, load, proj, Int.cast_one, Int.cast_neg]
  ring

private lemma permit_pos (hp : p ∈ full d m) (i : Fin d) :
    permit m p i 1 = if p i = m then 0 else 1 := by
  have h := (mem_full.mp hp).1 i
  unfold permit
  split_ifs <;> first | rfl | omega

private lemma permit_neg (hp : p ∈ full d m) (i : Fin d) :
    permit m p i (-1) = if p i = 0 then 0 else 1 := by
  have h := (mem_full.mp hp).1 i
  unfold permit
  split_ifs <;> first | rfl | omega

private lemma number_pos (hm : 1 ≤ m) (hp : p ∈ full d m) (i : Fin d) :
    0 < number m p i := by
  rw [number, permit_pos hp, permit_neg hp]
  split_ifs <;> first | omega | norm_num

private lemma pressure_nonneg (R : Rows m D v) (hp : p ∈ full d m) (i : Fin d) :
    0 ≤ pressure m v p i := by
  rw [pressure, permit_pos hp, permit_neg hp]
  split_ifs with hi hj hj
  · simp
  · simpa using R.hi p hp i hi
  · simpa using R.lo p hp i hj
  simp

/-- Every intact-array projection sum is nonnegative. -/
lemma load_nonneg (hm : 1 ≤ m) (R : Rows m D v) (hij : i ≠ j)
    (hp : p ∈ full d m) : 0 ≤ outgoing m i j (load v i j) p := by
  rw [load_eq hp hij]
  exact add_nonneg (mul_nonneg (number_pos hm hp j).le (pressure_nonneg R hp i))
    (mul_nonneg (number_pos hm hp i).le (pressure_nonneg R hp j))

lemma total_load (hm : 1 ≤ m) (R : Rows m D v) (hij : i ≠ j) :
    0 ≤ total m i j (load v i j) :=
  sum_nonneg fun _ hp => load_nonneg hm R hij hp

/-- Vanishing of the total load in one coordinate pair fixes the first
component on both of its walls. -/
lemma load_zero (hm : 1 ≤ m) (R : Rows m D v) (hij : i ≠ j)
    (hz : total m i j (load v i j) = 0) (hp : p ∈ full d m)
    (hw : p i = 0 ∨ p i = m) : v p i = 0 := by
  have he := (sum_eq_zero_iff_of_nonneg
    (s := full d m) (f := outgoing m i j (load v i j))
    (fun _ h => load_nonneg hm R hij h)).mp hz p hp
  rw [load_eq hp hij] at he
  have hi := mul_nonneg (number_pos hm hp i).le (pressure_nonneg R hp j)
  have hj := mul_nonneg (number_pos hm hp j).le (pressure_nonneg R hp i)
  have hx : number m p j * pressure m v p i = 0 := by linarith only [he, hi, hj]
  have hu := (mul_eq_zero.mp hx).resolve_left (number_pos hm hp j).ne'
  rw [pressure, permit_pos hp, permit_neg hp] at hu
  rcases hw with hlo | hhi
  · have hne : p i ≠ m := by omega
    rw [if_neg hne, if_pos hlo] at hu
    simpa using hu
  have hne : p i ≠ 0 := by omega
  rw [if_pos hhi, if_neg hne] at hu
  simpa using hu

end Jammed.Vacancy
