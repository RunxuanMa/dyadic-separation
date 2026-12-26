import Jammed.PopulationSlots
import Jammed.PopulationMultiplicity
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Concentration of the weight of a word

The proof uses finite sums and a second moment estimate. It will allow
an exact correction in a short suffix of the word, with no local limit
theorem required.
-/

noncomputable section
namespace Jammed.Population.Entropy
open Finset

variable {α : Type*} [Fintype α] (w : α → ℕ) (d : α → ℝ)

def mean : ℝ := ∑ a, d a * (w a:ℝ)
def variance : ℝ := ∑ a, d a * ((w a:ℝ)-mean w d)^2
def score {n : ℕ} (f : Fin n → α) : ℕ := ∑ i, w (f i)
def mass {n : ℕ} (f : Fin n → α) : ℝ := ∏ i, d (f i)
def centered {n : ℕ} (f : Fin n → α) : ℝ := score w f - n * mean w d

theorem mean_zero (hd : ∑ a, d a = 1) : ∑ a, d a * ((w a:ℝ)-mean w d) = 0 := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hd,one_mul,mean,sub_self]

theorem mass_sum (hd : ∑ a, d a = 1) (n : ℕ) :
    ∑ f : Fin n → α, mass d f = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (κ := fun _ : Fin n => α) (fun _ a => d a)]
  simp [hd]

private theorem next_sum (n : ℕ) (g : ℝ → ℝ) :
    ∑ f : Fin (n+1) → α, mass d f * g (centered w d f) =
      ∑ a, d a * ∑ f : Fin n → α,
        mass d f * g (((w a:ℝ)-mean w d) + centered w d f) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro f _
  change mass d (Fin.cons a f) * g (centered w d (Fin.cons a f)) = _
  have he : centered w d (Fin.cons a f) = ((w a:ℝ)-mean w d) + centered w d f := by
    simp only [centered,score,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
      Nat.cast_add,Nat.cast_one]
    ring
  rw [he]
  simp only [mass,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem moments (hd : ∑ a, d a = 1) (n : ℕ) :
    (∑ f : Fin n → α, mass d f * centered w d f) = 0 ∧
    (∑ f : Fin n → α, mass d f * (centered w d f)^2) = n * variance w d := by
  induction n with
  | zero => simp [centered,score]
  | succ n ih =>
    obtain ⟨hz,hv⟩ := ih
    have ht := mass_sum d hd n
    have hlin (x : ℝ) : (∑ f : Fin n → α, mass d f * (x + centered w d f)) = x := by
      simp only [mul_add,sum_add_distrib,← sum_mul,ht,hz,one_mul,add_zero]
    have hsq (x : ℝ) : (∑ f : Fin n → α, mass d f * (x + centered w d f)^2) =
        x^2 + n * variance w d := by
      have he (f : Fin n → α) : mass d f * (x + centered w d f)^2 =
          mass d f * x^2 + 2*x * (mass d f * centered w d f) +
            mass d f * (centered w d f)^2 := by ring
      simp only [he,sum_add_distrib,← sum_mul,← mul_sum,ht,hz,hv,one_mul,mul_zero,add_zero]
    constructor
    · rw [next_sum w d n (fun x => x)]
      simp only [hlin]
      exact mean_zero w d hd
    · rw [next_sum w d n (fun x => x^2)]
      simp only [hsq,mul_add,sum_add_distrib,← sum_mul,hd,one_mul,Nat.cast_add,Nat.cast_one]
      change variance w d + (n:ℝ)*variance w d = _
      ring

omit [Fintype α] in
theorem mass_nonneg (hd : ∀ a, 0 ≤ d a) {n : ℕ} (f : Fin n → α) :
    0 ≤ mass d f := prod_nonneg fun _ _ => hd _

theorem variance_nonneg (hd : ∀ a, 0 ≤ d a) :
    0 ≤ variance w d := sum_nonneg fun a _ => mul_nonneg (hd a) (sq_nonneg _)

def typical (n : ℕ) (b : ℝ) : Finset (Fin n → α) :=
  univ.filter (fun f => |centered w d f| ≤ b)

theorem typical_mass (hd : ∀ a, 0 ≤ d a) (hs : ∑ a, d a = 1)
    {n : ℕ} {b : ℝ} (hb : 0 < b) (hv : 2*n*variance w d ≤ b^2) :
    1/2 ≤ ∑ f ∈ typical w d n b, mass d f := by
  have hpt (f : Fin n → α) : mass d f * b^2 - mass d f * (centered w d f)^2 ≤
      (if |centered w d f| ≤ b then mass d f else 0) * b^2 := by
    split
    · exact sub_le_self _ (mul_nonneg (mass_nonneg d hd _) (sq_nonneg _))
    · rename_i h
      rw [zero_mul,sub_nonpos]
      apply mul_le_mul_of_nonneg_left _ (mass_nonneg d hd _)
      simpa only [sq_abs] using pow_le_pow_left₀ hb.le (le_of_not_ge h) 2
  have hh := sum_le_sum (s := univ) (fun f _ => hpt f)
  rw [sum_sub_distrib,← sum_mul,mass_sum d hs,(moments w d hs n).2,
    ← sum_mul,← sum_filter] at hh
  apply le_of_mul_le_mul_right _ (pow_pos hb 2)
  unfold typical
  linarith only [hh,hv]

end Jammed.Population.Entropy
