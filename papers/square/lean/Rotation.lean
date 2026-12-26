import RectScore

/-! A fixed small positive rotation for both grid axes. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Filter

/-- The loose cutoff avoids any appeal to a rate of equidistribution. -/
def Large (j : ℕ) : Prop := 3 ≤ j ∧ 10^55 ≤ W j ∧ 10^55 ≤ V j

theorem large_eventually : ∀ᶠ j in atTop, Large j := by
  filter_upwards [eventually_ge_atTop (10^55:ℕ)] with j hj
  obtain ⟨hm,hk,_⟩ := lower j
  unfold Large W V
  norm_num at hj ⊢
  omega

def hor (j : ℕ) := (L j:ℤ) * V j
def ver (j : ℕ) := -((H j:ℤ) * W j)

lemma twice_hor (j : ℕ) : 2 * hor j = X j := by rw [hor,hor_step,mul_assoc]

lemma twice_ver (j : ℕ) : 2 * ver j = 2-X j := by
  unfold ver; linarith [transition j,hor_step j]

lemma phase_eq (j : ℕ) (x y : ℤ) : phase j x y = hor j * x + ver j * y := by
  unfold phase hor ver; ring

def Approx (j : ℕ) (a : ℤ) : Prop :=
  ∃ q p r : ℤ, |q| ≤ 10^17 ∧ q*(2*a) = P j/2*p+r ∧
    P j/2 ≤ 10^16*r ∧ 10^15*r ≤ P j/2

variable {j : ℕ}

/-- Numerators from 3784796725797431² - 3·2185153408467161² = -2. -/
lemma linear_approx (hj : Large j) :
    3*W j ≤ 10^16*(13110920450802966*V j-7569593451594862*W j) ∧
    10^15*(13110920450802966*V j-7569593451594862*W j) ≤ W j := by
  have he : W j ^ 2 + 39 = 3 * V j ^ 2 := by
    unfold W V; exact_mod_cast pell j
  obtain ⟨_,hw,hv⟩ := hj
  have he' : (10^55:ℤ)^2 ≤ W j ^ 2 := pow_le_pow_left₀ (by norm_num) hw 2
  norm_num at hw hv ⊢
  constructor
  · by_contra! h
    have h₁ : 131109204508029660000000000000000 * V j ≤
        75695934515948620000000000000003 * W j := by linarith
    have h₂ := mul_self_le_mul_self (by unfold V; positivity) h₁
    linarith
  · by_contra! h
    have h₁ : 7569593451594862000000000000001 * W j ≤
        13110920450802966000000000000000 * V j := by linarith
    have h₂ := mul_self_le_mul_self (by unfold W; positivity) h₁
    linarith

lemma phase_approx (hj : Large j) :
    ∃ r : ℤ, 85220982930219279 * X j = P j/2 * 46902354804003760 + r ∧
      3*(P j/2) ≤ 10^16*r ∧ 10^15*r ≤ P j/2 := by
  obtain ⟨h₁,h₂⟩ := linear_approx hj
  have hv : 0 ≤ V j := by unfold V; omega
  have hd : 39 * (L j:ℤ) = 3 * V j + 9 * W j := by
    unfold W V; exact_mod_cast (dual_formula j).1
  have he := congrArg (· * V j) hd
  dsimp at he
  refine ⟨(13110920450802966*V j-7569593451594862*W j)*V j,?_⟩
  rw [hor_step,period_area]
  refine ⟨by linarith,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_right h₁ hv]
  · linarith [mul_le_mul_of_nonneg_right h₂ hv]

theorem approx_hor (hj : Large j) : Approx j (hor j) := by
  obtain ⟨r,he,hl,hu⟩ := phase_approx hj
  have hp := (geom_bounds hj.1).2.2
  exact ⟨85220982930219279,46902354804003760,r,by norm_num,
    by rwa [twice_hor],by linarith,hu⟩

theorem approx_ver (hj : Large j) : Approx j (ver j) := by
  obtain ⟨r,he,hl,hu⟩ := phase_approx hj
  have hp : 10^55 ≤ P j/2 := by
    rw [period_area]
    exact hj.2.1.trans (le_mul_of_one_le_right (by unfold W; omega)
      ((by norm_num : (1:ℤ) ≤ 10^55).trans hj.2.2))
  refine ⟨-85220982930219279,46902354804003760,r-2*85220982930219279,by norm_num,?_,?_,?_⟩
  · rw [twice_ver]; linarith
  · linarith
  · linarith

end Separation.Square.InfiniteJumps.Grid
