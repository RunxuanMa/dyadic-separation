import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The norm -39 orbit in TwoPeaks §1.  H is minus the signed Bézout
coefficient R'.  All indices begin at zero.
-/

noncomputable section
namespace Separation.Square.InfiniteJumps

private def orbit : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (3, 4)
    (fun _ p => (7*p.1 + 12*p.2, 4*p.1 + 7*p.2))

def M (j : ℕ) := (orbit j).1
def k (j : ℕ) := (orbit j).2
def population (j : ℕ) := (M j + 1) * (k j + 1) / 2
def period (j : ℕ) := 2 * M j * k j

private def dual : ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (1, 1)
    (fun _ p => (7*p.1 + 12*p.2, 4*p.1 + 7*p.2))

def L (j : ℕ) := (dual j).1
def H (j : ℕ) := (dual j).2
def Z (j : ℕ) := 2 * L j * k j
def T (j : ℕ) := Z j - 1

lemma M_step (j : ℕ) : M (j+1) = 7*M j + 12*k j := rfl
lemma k_step (j : ℕ) : k (j+1) = 4*M j + 7*k j := rfl
lemma L_step (j : ℕ) : L (j+1) = 7*L j + 12*H j := rfl
lemma H_step (j : ℕ) : H (j+1) = 4*L j + 7*H j := rfl

theorem pell (j : ℕ) : M j ^ 2 + 39 = 3 * k j ^ 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [M_step, k_step]
    linarith

theorem closed_form (j : ℕ) :
    M j + Real.sqrt 3 * k j =
    (3 + 4 * Real.sqrt 3) * (2 + Real.sqrt 3) ^ (2*j) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  induction j with
  | zero =>
    change (↑(3 : ℕ) + Real.sqrt 3 * ↑(4 : ℕ) : ℝ) = _
    norm_num
    ring
  | succ j ih =>
    rw [M_step, k_step, Nat.mul_succ, pow_add, ← mul_assoc, ← ih]
    push_cast
    ring_nf
    rw [hs, show Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 by rw [pow_succ, hs]]
    ring

theorem parity (j : ℕ) : M j % 2 = 1 ∧ k j % 2 = 0 ∧ H j % 2 = 1 := by
  induction j with
  | zero => decide
  | succ j ih => rw [M_step, k_step, H_step]; omega

theorem lower (j : ℕ) : j + 3 ≤ M j ∧ j + 4 ≤ k j ∧ 1 ≤ H j ∧ 1 ≤ L j := by
  induction j with
  | zero => decide
  | succ j ih => rw [M_step, k_step, H_step, L_step]; omega

theorem bezout (j : ℕ) :
    L j * k j = H j * M j + 1 ∧ M j * L j + 9 = 3 * k j * H j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [M_step, k_step, H_step, L_step]
    constructor <;> linarith [ih.1, ih.2]

theorem coprime (j : ℕ) : Nat.Coprime (M j) (k j) := by
  have d₁ := dvd_mul_of_dvd_right (Nat.gcd_dvd_left (M j) (k j)) (H j)
  have d₂ := dvd_mul_of_dvd_right (Nat.gcd_dvd_right (M j) (k j)) (L j)
  rw [(bezout j).1] at d₂
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right d₁).mp d₂)

theorem dual_formula (j : ℕ) :
    39 * L j = 3 * k j + 9 * M j ∧ 39 * H j = M j + 9 * k j := by
  induction j with
  | zero => decide
  | succ j ih => rw [M_step, k_step, L_step, H_step]; omega

theorem population_exact (j : ℕ) :
    2 * population j = (M j + 1) * (k j + 1) := by
  obtain ⟨d,hd⟩ : 2 ∣ M j + 1 := by have := parity j; omega
  unfold population
  rw [hd, mul_assoc]
  omega

theorem population_lower (j : ℕ) : j + 10 ≤ population j := by
  have := Nat.mul_le_mul (Nat.add_le_add_right (lower j).1 1)
    (Nat.add_le_add_right (lower j).2.1 1)
  nlinarith [population_exact j]

theorem population_strict : StrictMono population := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hm : M j + 1 < M (j+1) + 1 := by rw [M_step]; have := lower j; omega
  have hk : k j + 1 < k (j+1) + 1 := by rw [k_step]; have := lower j; omega
  have h := Nat.mul_lt_mul_of_lt_of_lt hm hk
  rw [← population_exact, ← population_exact] at h
  omega

theorem period_pos (j : ℕ) : 0 < period j := by
  obtain ⟨hm,hk,-⟩ := lower j
  unfold period
  exact Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)

theorem T_succ (j : ℕ) : T j + 1 = Z j := by
  unfold T Z
  rw [mul_assoc, (bezout j).1]
  omega

theorem T_square (j : ℕ) :
    T j ^ 2 = 1 + 2 * L j * H j * period j := by
  have h : T j = 2 * (H j * M j) + 1 := by
    have ht := T_succ j
    unfold Z at ht
    rw [mul_assoc, (bezout j).1] at ht
    omega
  rw [h]
  unfold period
  have hb := congrArg (fun x => 4 * (H j * M j) * x) (bezout j).1
  dsimp at hb
  linarith

end Separation.Square.InfiniteJumps
