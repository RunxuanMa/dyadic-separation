import Separation.JumpLowerGrid
import Separation.JumpTiltBend

/-! # Upper bound on midpoint losses above the fourth-root scale -/
noncomputable section
namespace Separation.Square.Jump
open JumpMesh Filter Set Topology

def Ceiling (n : ℕ) (d A D C H δ : ℝ) : Prop :=
  ∀ x r : ℝ, 1/root n ≤ r → r ≤ δ → A ≤ x-r → x+r ≤ D →
    2*value n (x*d) - value n ((x-r)*d) - value n ((x+r)*d) + 2*toll n C ≤
      H*r^2*(n:ℝ)^2

variable {ρ A D C κ H δ d x r : ℝ} {n : ℕ}

lemma root_sq (n : ℕ) : root n ^ 2 = Real.sqrt n :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

lemma root_grid (hn : 0 < n) : 1/(8*(n:ℝ)) ≤ 1/root n := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hq : Real.sqrt n ≤ (n:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hu : root n ≤ (n:ℝ) :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  exact one_div_le_one_div_of_le (by unfold root;positivity) (by linarith)

theorem ceiling_exists (hd : Density ρ) (hA : 1/2 < A) (hD : D < 1) (hC : 0 < C) :
    ∃ H δ : ℝ, 0 < H ∧ 0 < δ ∧ ∀ᶠ n : ℕ in atTop, Ceiling n (step ρ n) A D C H δ := by
  let η := min (1/4) (1-D)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  let L := 16*(16*(4/η^2+1))+1000000
  have hL : 0 < L := by unfold L; positivity
  have hA' : 0 < A := by linarith
  have hE : 0 < approxConstant ρ A := by unfold approxConstant; positivity
  refine ⟨L/2+2*approxConstant ρ A+4*C, η^2/4, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2,eventually_small hd.1] with n hn hs
  intro x r hr hr' hl hu
  have hn' : 0 < n := by omega
  have hr₀ : 0 < r := lt_of_lt_of_le (by unfold root;positivity) hr
  have h1 : η ≤ x^2 := (min_le_left _ _).trans (by nlinarith)
  have h2 : x^2 ≤ 1-η := by nlinarith [show η ≤ 1-D from min_le_right _ _]
  have hg := grid_lower hn' hr₀ (hA.le.trans hl) (hu.trans hD.le) hη h1 h2
    ((root_grid hn').trans hr) hr'
  have e := fun s => @approximation n s A ρ hd hn hs hA'
  have el := (abs_le.mp (e _ hl (by linarith))).1
  have em := (abs_le.mp (e x (by linarith) (by linarith))).2
  have er := (abs_le.mp (e (x+r) (by linarith) (by linarith))).1
  have he : 2*scaled n (step ρ n) x - scaled n (step ρ n) (x-r) -
      scaled n (step ρ n) (x+r) ≤ L*r^2 + 4*(approxConstant ρ A/Real.sqrt n) :=
    by unfold L;linarith only [hg,el,em,er]
  unfold scaled at he
  rw [← mul_div_assoc (2:ℝ),← sub_div,← sub_div,div_le_iff₀ (by positivity : 0 < (n:ℝ)^2)] at he
  have hsq : 1/Real.sqrt n ≤ r^2 := by
    rw [← root_sq,← one_pow 2,← div_pow]
    exact pow_le_pow_left₀ (by unfold root; positivity) hr _
  have hcost (P : ℝ) (hp : 0 < P) : P/Real.sqrt n*(n:ℝ)^2 ≤ P*r^2*(n:ℝ)^2 := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hp.le) (sq_nonneg _)
  unfold toll
  linarith only [he,hcost C hC,hcost _ hE]

end Separation.Square.Jump
