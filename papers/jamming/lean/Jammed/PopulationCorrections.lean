import Jammed.PopulationPadding
import Jammed.PopulationGibbs

/-! # A two-sided bound at every interior target weight

The loss is linear in the number of suffix letters. For weights
within O(√n) of the tilted mean, this number is O(√n) as well.
-/

noncomputable section
namespace Jammed.Population.Entropy
open Finset Slots

variable {α : Type*} [Fintype α] (w : α → ℕ) (θ : ℝ) (Q : ℕ)

def loss := |pressure w θ| + Q*|θ|

variable {w Q} {B h t n k : ℕ} {b : ℝ}

private theorem prefix_exponent {s : ℕ} (hl : s + B ≤ k) (hu : k+B ≤ s + Q*t) :
    (s:ℝ)*θ - h * pressure w θ ≤
      (k:ℝ)*θ - ((h+t:ℕ):ℝ)*pressure w θ + t*loss w θ Q := by
  have h₁ : (s:ℝ) ≤ k := by exact_mod_cast show s ≤ k by omega
  have h₂ : (k:ℝ) ≤ s + (Q:ℝ)*t := by exact_mod_cast show k ≤ s + Q*t by omega
  have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs θ) (sub_nonneg.mpr h₁)
  have h₄ := mul_le_mul_of_nonneg_right (show (k:ℝ)-s ≤ Q*t by linarith only [h₂]) (abs_nonneg θ)
  have h₅ := mul_le_mul_of_nonneg_left (le_abs_self (pressure w θ)) (Nat.cast_nonneg t)
  rw [Nat.cast_add,loss]
  linarith only [h₃,h₄,h₅]

variable [Nonempty α]

theorem coefficient_lower (hw : CanFill w Q B) (hb : 0 < b)
    (hv : 2*h*spread w θ ≤ b^2)
    (hl : h * slope w θ + b + B ≤ k) (hu : (k:ℝ) + B ≤ h * slope w θ - b + Q*t) :
    Real.exp (((h+t:ℕ):ℝ) * pressure w θ - k*θ - t*loss w θ Q - Real.log 2) ≤
      (((inventory w)^(h+t)).coeff k : ℝ) := by
  let S := typical w (gibbs w θ) h b
  let A := (k:ℝ)*θ - ((h+t:ℕ):ℝ)*pressure w θ + t*loss w θ Q
  have hs (f : Fin h → α) (hf : f ∈ S) :
      score w f + B ≤ k ∧ k+B ≤ score w f + Q*t := padding_bounds hl hu hf
  have hcard := append_injection hw S hs
  have hmass : 1/2 ≤ ∑ f ∈ S, mass (gibbs w θ) f :=
    typical_mass w _ (gibbs_nonneg w θ) (gibbs_sum w θ) hb hv
  have he : 1/2 ≤ (S.card:ℝ) * Real.exp A := by
    rw [← nsmul_eq_mul,← sum_const]
    refine hmass.trans (sum_le_sum fun f hf => ?_)
    rw [word_mass]
    exact Real.exp_le_exp.mpr (prefix_exponent θ (hs f hf).1 (hs f hf).2)
  apply le_trans _ (Nat.cast_le.mpr hcard)
  rw [show ((h+t:ℕ):ℝ)*pressure w θ-k*θ-t*loss w θ Q-Real.log 2 =
    -Real.log 2 - A by unfold A; ring,Real.exp_sub,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ) < 2),div_le_iff₀ (Real.exp_pos _),← one_div]
  exact he

def tolerance (w : α → ℕ) (θ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (2*n*spread w θ + 1)

def reserve (w : α → ℕ) (θ : ℝ) (Q B n k : ℕ) : ℕ :=
  ⌈(|(k:ℝ)-n*slope w θ| + tolerance w θ n + B) /
    min (slope w θ) (Q-slope w θ)⌉₊

theorem coefficient_estimate (hw : CanFill w Q B) (hm : 0 < slope w θ)
    (hm' : slope w θ < Q) (ht : reserve w θ Q B n k ≤ n) :
    0 < ((inventory w)^n).coeff k ∧
    (n:ℝ)*pressure w θ-k*θ-reserve w θ Q B n k*loss w θ Q-Real.log 2 ≤
      Real.log (((inventory w)^n).coeff k) ∧
    Real.log (((inventory w)^n).coeff k) ≤ (n:ℝ)*pressure w θ-k*θ := by
  let t := reserve w θ Q B n k
  let h := n-t
  have hh : h+t = n := Nat.sub_add_cancel ht
  have he : (h:ℝ)+t = n := by exact_mod_cast hh
  have hd : 0 < min (slope w θ) (Q-slope w θ) := lt_min hm (sub_pos.mpr hm')
  have hr : |(k:ℝ)-n*slope w θ| + tolerance w θ n + B ≤
      (t:ℝ)*min (slope w θ) (Q-slope w θ) := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have h₁ := hr.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg t))
  have h₂ := hr.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg t))
  have h₃ := congrArg (fun x : ℝ => x*slope w θ) he
  have hl : h * slope w θ + tolerance w θ n + B ≤ k := by
    linarith only [h₁,h₃,neg_le_abs ((k:ℝ)-n*slope w θ)]
  have hu : (k:ℝ) + B ≤ h * slope w θ - tolerance w θ n + Q*t := by
    linarith only [h₂,h₃,le_abs_self ((k:ℝ)-n*slope w θ)]
  have hd' := spread_nonneg w θ
  have hb : 0 < tolerance w θ n := by unfold tolerance; positivity
  have hv : 2*h*spread w θ ≤ (tolerance w θ n)^2 := by
    rw [tolerance,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (show (h:ℝ) ≤ n by
      linarith only [he,show (0:ℝ) ≤ t by positivity]) hd']
  have hw' := coefficient_lower θ hw hb hv hl hu
  rw [hh] at hw'
  have hp := lt_of_lt_of_le (Real.exp_pos _) hw'
  exact ⟨by exact_mod_cast hp,(Real.le_log_iff_exp_le hp).mpr hw',
    (Real.log_le_iff_le_exp hp).mpr (coefficient_upper w θ n k)⟩

end Jammed.Population.Entropy
