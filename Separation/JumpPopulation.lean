import Separation.JumpStaggerBase
import Mathlib.Data.Nat.Factorial.Basic

/-! # Many near-square factorizations of the same population -/
namespace Separation.Square.Stagger

/-- For every requested multiplicity and minimum population, choose a
single population with many distinct widths, ordered by increasing width. -/
theorem populations (r L : ℕ) :
    ∃ (n : ℕ) (m k : Fin (r+1) → ℕ), L ≤ n ∧ StrictMono m ∧
      ∀ i, 1 ≤ m i ∧ m i < k i ∧ 9*k i ≤ 10*m i ∧ (m i+1)*(k i+1) = n := by
  let B := 42*(r+1)
  let b (i : Fin (r+1)) := 41*(r+1) + i.val
  let A := (L+1)*B.factorial
  have ha : L+1 ≤ A := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hp : 0 < A := by omega
  have hb (i) : 41 ≤ b i ∧ b i < B ∧ 41*B ≤ 42*b i := by
    unfold b B
    omega
  have fact (i) : ∃ k : ℕ, A*b i-1 < k ∧ 9*k ≤ 10*(A*b i-1) ∧
      (A*b i-1+1)*(k+1) = (A*B)^2 := by
    obtain ⟨hl,hu,hr⟩ := hb i
    have hb' : 0 < b i := by omega
    have hm : 41 ≤ A*b i := hl.trans (Nat.le_mul_of_pos_left _ hp)
    have hd : b i ∣ A*B^2 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_factorial hb' hu.le) _) _
    obtain ⟨q,hq⟩ := hd
    have hlt : A*b i < q := by
      apply Nat.lt_of_mul_lt_mul_left (a := b i)
      calc
        b i * (A*b i) = A * (b i)^2 := by ring
        _ < A * B^2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hu (by decide)) hp
        _ = _ := hq
    have hk : 19*q ≤ 20*(A*b i) := by
      have hx : 19*B^2 ≤ 20*(b i)^2 := by
        have hh := Nat.pow_le_pow_left hr 2
        linarith only [hh,Nat.zero_le (b i ^ 2)]
      apply Nat.le_of_mul_le_mul_left _ hb'
      calc
        b i * (19*q) = 19 * (b i*q) := by ring
        _ = 19*(A*B^2) := by rw [hq]
        _ ≤ b i * (20*(A*b i)) := by linarith [Nat.mul_le_mul_left A hx]
    refine ⟨q-1,by omega,by omega,?_⟩
    rw [Nat.sub_add_cancel (by omega : 1 ≤ A*b i),Nat.sub_add_cancel (by omega : 1 ≤ q)]
    calc
      A*b i*q = A * (b i*q) := by ring
      _ = _ := by rw [← hq];ring
  choose k hk using fact
  refine ⟨(A*B)^2,fun i => A*b i-1,k,?_,?_,?_⟩
  · have hb' : 0 < B := by unfold B;omega
    have h := Nat.le_mul_of_pos_right A hb'
    nlinarith
  · intro i j hij
    have hh : b i < b j := Nat.add_lt_add_left hij _
    have h1 := Nat.mul_lt_mul_of_pos_left hh hp
    have h2 := Nat.le_mul_of_pos_left (b i) hp
    have h3 := hb i
    dsimp
    omega
  intro i
  exact ⟨by change 1 ≤ A*b i-1;have hy := Nat.le_mul_of_pos_left (b i) hp;have hx := (hb i).1;omega,hk i⟩

end Separation.Square.Stagger
