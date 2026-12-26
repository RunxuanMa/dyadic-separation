import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact minima of the two reduced real optimization problems.
This module proves the optimization after elimination of the contact rows.
It does not assert equality of a reduced set with a full jet set. -/
noncomputable section
namespace Separation.FourthMin
open Real

def q16 : ℝ := √((6+2*√3)/5)
def t16 : ℝ := √(3*(√2/2)*q16/4)

def admissible16 : Set ℝ :=
  {t | 0 ≤ t ∧ ∃ q : ℝ, 0 ≤ q ∧ 6+2*√3 ≤ 5*q^2 ∧ 3*(√2/2)*q ≤ 4*t^2}

theorem min16 : IsLeast admissible16 t16 := by
  have q2 : q16^2 = (6+2*√3)/5 := Real.sq_sqrt (by positivity)
  have hq : 0 ≤ q16 := Real.sqrt_nonneg _
  have t2 : t16^2 = 3*(√2/2)*q16/4 := Real.sq_sqrt (by positivity)
  refine ⟨⟨Real.sqrt_nonneg _,q16,hq,by linarith,by linarith⟩,?_⟩
  rintro t ⟨ht,q,hq',h1,h2⟩
  have hq0 : q16 ≤ q := by nlinarith
  have hm := mul_le_mul_of_nonneg_left hq0 (by positivity : 0 ≤ 3*(√2/2))
  nlinarith

theorem t16_power : t16^4 = 9*((6+2*√3)/5)/32 := by
  have hq : 0 ≤ q16 := Real.sqrt_nonneg _
  rw [show t16^4 = (t16^2)^2 by ring,show t16^2 = _ from
    (Real.sq_sqrt (by positivity : 0 ≤ 3*(√2/2)*q16/4))]
  rw [div_pow,mul_pow,mul_pow,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      show q16^2 = (6+2*√3)/5 from Real.sq_sqrt (by positivity)]
  ring

def rows (b M N x y r z : ℝ) : Prop :=
  0 ≤ y+b ∧ 0 ≤ y-x-b ∧ 0 ≤ M-x-y ∧ 0 ≤ b+r+z ∧ 0 ≤ N+r-z ∧
  0 ≤ z-b ∧ 0 ≤ x ∧ 0 ≤ -r

theorem eliminate (b M N : ℝ) :
    (∃ x y r z, rows b M N x y r z) ↔ |b| ≤ M ∧ |b| ≤ N := by
  constructor
  · rintro ⟨x,y,r,z,h1,h2,h3,h4,h5,h6,h7,h8⟩
    rw [abs_le,abs_le]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  rintro ⟨h1,h2⟩
  have h3 := le_abs_self b
  have h4 := neg_le_abs b
  exact ⟨0,|b|,0,|b|,by unfold rows; exact
    ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,le_rfl,by simp⟩⟩

def shape (b M N : ℝ) : ℝ := 16*b^2+(M+b)^2+(N-b)^2

theorem curvature {a b M N p : ℝ} (hm : |b| ≤ M) (hn : |b| ≤ N)
    (h1 : 0 ≤ p-M+a^2/2) (h2 : 0 ≤ -N-p+a^2/2) :
    shape b M N ≤ 5*a^4 := by
  have hab : 2*|b| ≤ a^2 := by linarith
  have hsq := pow_le_pow_left₀ (by positivity) hab 2
  rw [mul_pow,sq_abs] at hsq
  have h3 : 0 ≤ M+b := by linarith [neg_le_abs b]
  have h4 : 0 ≤ N-b := by linarith [le_abs_self b]
  have hsum : M+b+(N-b) ≤ a^2 := by linarith
  have h5 := pow_le_pow_left₀ (add_nonneg h3 h4) hsum 2
  unfold shape
  nlinarith only [h5,hsq,mul_nonneg h3 h4]

def t19 : ℝ := √(√(4/√3+12/5))
def admissible19 : Set ℝ :=
  {a | 0 ≤ a ∧ ∃ b M N p x y r z : ℝ, rows b M N x y r z ∧
     0 ≤ p-M+a^2/2 ∧ 0 ≤ -N-p+a^2/2 ∧
     40+24*√3 ≤ 2*√3*shape b M N}

theorem t19_power : t19^4 = 4/√3+12/5 := by
  unfold t19
  rw [show (√(√(4/√3+12/5)))^4 = ((√(√(4/√3+12/5)))^2)^2 by ring,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]

theorem min19 : IsLeast admissible19 t19 := by
  have hc : 0 < √3 := by positivity
  have ht : 10*√3*t19^4 = 40+24*√3 := by
    rw [t19_power]
    field_simp
    ring
  constructor
  · let b := t19^2/2
    have hb : 0 ≤ b := by unfold b; positivity
    have ha : |b| ≤ b := (abs_of_nonneg hb).le
    obtain ⟨x,y,r,z,hr⟩ := (eliminate b b b).mpr ⟨ha,ha⟩
    refine ⟨Real.sqrt_nonneg _,b,b,b,0,x,y,r,z,hr,by unfold b; linarith,
      by unfold b; linarith,?_⟩
    rw [← ht]
    exact le_of_eq (by unfold shape b; ring)
  rintro a ⟨ha,b,M,N,p,x,y,r,z,h,h1,h2,h3⟩
  obtain ⟨hm,hn⟩ := (eliminate b M N).mp ⟨x,y,r,z,h⟩
  have hh := mul_le_mul_of_nonneg_left (curvature hm hn h1 h2) (by positivity : 0 ≤ 2*√3)
  apply le_of_not_gt
  intro hlt
  have h4 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt ha (by decide : (4:ℕ) ≠ 0))
      (by positivity : 0 < 10*√3)
  linarith only [h3,hh,ht,h4]

def scale (D L t : ℝ) := D*t/L^(3/4:ℝ)

theorem scaled {S : Set ℝ} {t D L : ℝ} (h : IsLeast S t) (hD : 0 < D) (hL : 0 < L)
    (ht : 0 < t) : 0 < scale D L t ∧ IsLeast (scale D L '' S) (scale D L t) := by
  refine ⟨by unfold scale; positivity,⟨t,h.1,rfl⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.2 hv) hD.le) (by positivity)

theorem scaled16 {D L : ℝ} (hd : 0 < D) (hl : 0 < L) :
    0 < scale D L t16 ∧ IsLeast (scale D L '' admissible16) (scale D L t16) :=
  scaled min16 hd hl (by unfold t16 q16; positivity)

theorem scaled19 {D L : ℝ} (hd : 0 < D) (hl : 0 < L) :
    0 < scale D L t19 ∧ IsLeast (scale D L '' admissible19) (scale D L t19) :=
  scaled min19 hd hl (by unfold t19; positivity)

end Separation.FourthMin
