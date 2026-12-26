import Orbit
import Phase

/-! Arithmetic of the finite phase cuts. -/

namespace Separation.Square.InfiniteJumps

theorem large_coordinates {j : ℕ} (hj : 3 ≤ j) :
    10000 ≤ M j ∧ 7000 ≤ k j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j _ h => rw [M_step, k_step]; omega

theorem ratio_bounds {j : ℕ} (hj : 3 ≤ j) :
    27518078 * (period j : ℤ) < 100000000 * (Z j : ℤ) ∧
    100000000 * (Z j : ℤ) < 27518080 * (period j : ℤ) := by
  obtain ⟨hm,hk⟩ := large_coordinates hj
  have hM : 10000 ≤ (M j : ℤ) := by exact_mod_cast hm
  have hK : 7000 ≤ (k j : ℤ) := by exact_mod_cast hk
  have hp : (M j : ℤ) ^ 2 + 39 = 3 * (k j : ℤ) ^ 2 := by exact_mod_cast pell j
  have hd : 39 * (L j : ℤ) = 3 * (k j : ℤ) + 9 * M j := by
    exact_mod_cast (dual_formula j).1
  have hs : (10000 : ℤ) ^ 2 ≤ (M j : ℤ)^2 := by nlinarith
  have a : 173205042 * (M j : ℤ) < 300000000 * (k j : ℤ) := by
    by_contra! he
    have h := mul_self_le_mul_self (by omega) he
    linarith
  have b : 300000000 * (k j : ℤ) < 173205120 * (M j : ℤ) := by
    by_contra! he
    have h := mul_self_le_mul_self (by omega) he
    linarith
  have ha : 27518078 * (M j : ℤ) < 100000000 * (L j : ℤ) := by omega
  have hb : 100000000 * (L j : ℤ) < 27518080 * (M j : ℤ) := by omega
  have hc : (0 : ℤ) < 2 * k j := by omega
  unfold period Z
  push_cast
  constructor <;> linarith [mul_lt_mul_of_pos_right ha hc, mul_lt_mul_of_pos_right hb hc]

theorem period_form (j : ℕ) :
    ∃ a b : ℤ, (period j : ℤ) = 4*(a*M j) ∧ (Z j : ℤ) = 2*(b*M j)+2 := by
  obtain ⟨d,hd⟩ : 2 ∣ k j := by have := parity j; omega
  refine ⟨d,H j,?_,?_⟩
  · unfold period
    rw [hd]
    push_cast
    ring
  · unfold Z
    rw [mul_assoc, (bezout j).1]
    push_cast
    ring

/-- A wall is an integral multiple of the horizontal index M. -/
def Away (w m e : ℤ) : Prop := ∀ a : ℤ, e ≤ |m - a*w|

theorem avoid_cuts {w p z m e : ℤ} (he : 0 ≤ e)
    (hp : 1000000 ≤ p)
    (hz₁ : 27518078*p < 100000000*z) (hz₂ : 100000000*z < 27518080*p)
    (hf : ∃ a b : ℤ, p = 4*(a*w) ∧ z = 2*(b*w)+2)
    (far : Away w m (e+40)) (ha : p-3*z-e ≤ 2*m) (hb : 4*m ≤ p-2*z+e) :
    Strip p z m ∧ OffCuts p z m := by
  obtain ⟨a,b,h₁,h₂⟩ := hf
  have h₀ := far (2*a-3*b)
  have h₃ := far (a-b)
  have hc := far (37*b-20*a)
  have hd := far (8*b-4*a)
  simp only [sub_mul, mul_assoc, le_abs] at h₀ h₃ hc hd
  exact ⟨⟨hp, by omega, hz₁, hz₂, by omega, by omega⟩, by unfold OffCuts; omega⟩

theorem normalize_phase {j : ℕ} (hj : 3 ≤ j) {m e : ℤ} (he : 0 ≤ e)
    (far : Away (M j) m (e+45))
    (ha : (period j : ℤ) - 3 * Z j - e ≤ 2*m) (hb : 2*m ≤ (Z j : ℤ) + e) :
    ∃ r : ℤ, (r = m ∨ r = (period j : ℤ)/2 - Z j - 1 - m) ∧
      Strip (period j) (Z j) r ∧ OffCuts (period j) (Z j) r := by
  obtain ⟨hm,hk⟩ := large_coordinates hj
  have hp : 1000000 ≤ (period j : ℤ) := by
    unfold period
    exact_mod_cast (show 1000000 ≤ 2*M j*k j by nlinarith)
  obtain ⟨hz₁,hz₂⟩ := ratio_bounds hj
  by_cases h : 4*m ≤ (period j : ℤ) - 2*Z j
  · refine ⟨m,.inl rfl,avoid_cuts he hp hz₁ hz₂ (period_form j) ?_ ha (by omega)⟩
    intro c
    exact le_trans (by omega) (far c)
  obtain ⟨a,b,h₁,h₂⟩ := period_form j
  refine ⟨_,.inr rfl,avoid_cuts (e := e+2) (by omega) hp hz₁ hz₂
    (period_form j) ?_ (by omega) (by omega)⟩
  intro c
  have hfar := far (2*a-2*b-c)
  simp only [sub_mul, mul_assoc, le_abs] at hfar ⊢
  omega

end Separation.Square.InfiniteJumps
