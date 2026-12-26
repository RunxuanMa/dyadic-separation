import Oscillation

/-! Uniform estimate for all terms outside the target corners. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset

variable {j : ℕ} {b : ℝ}

lemma v_line (hj : Large j) (hb : |b| ≤ 1) (m x a d : ℤ) :
    |∑ y ∈ Icc 0 (V j), summand j b m x a (y-2) d| ≤ 2*budget (V j) := by
  have h := row_bound hj.1 (by unfold V; omega : 0 ≤ V j) (approx_ver hj)
    (reg_vert hj.1 hb (2+d) (x-a)) (hor j*x-2*ver j-m)
  unfold rowSum at h
  simp only [summand,phase_eq,show ∀ y : ℤ, y-2-d = y-(2+d) by intro y; ring,
    show ∀ y : ℤ, hor j*x+ver j*(y-2)-m = ver j*y+(hor j*x-2*ver j-m) by intro y; ring]
  exact h

lemma h_line (hj : Large j) (hb : |b| ≤ 1) (m a y d : ℤ) :
    |∑ x ∈ Icc 0 (W j), summand j b m (x-2) a y d| ≤ 2*budget (W j) := by
  have h := row_bound hj.1 (by unfold W; omega : 0 ≤ W j) (approx_hor hj)
    (reg_horiz hj.1 hb (2+a) (y-d)) (ver j*y-2*hor j-m)
  unfold rowSum at h
  simp only [summand,phase_eq,show ∀ x : ℤ, x-2-a = x-(2+a) by intro x; ring,
    show ∀ x : ℤ, hor j*(x-2)+ver j*y-m = hor j*x+(ver j*y-2*hor j-m) by intro x; ring]
  exact h

lemma src_vertical (hj : Large j) (hb : |b| ≤ 1) (m x a : ℤ) :
    |src (V j) (summand j b m x a)| ≤ 4*(2*budget (V j)) :=
  border_bound _ _ _ (fun d _ => v_line hj hb m x a d)

lemma ts_bound (hj : Large j) (hb : |b| ≤ 1) (m : ℤ) :
    |crossOp (tgt (W j)) (src (V j)) (summand j b m)| ≤
      4*(((W j:ℝ)+1)*(4*(2*budget (V j)))) := by
  unfold crossOp tgt
  refine border_bound _ _ _ (fun x _ => line_bound (by unfold W; omega) _ _ ?_)
  intro a _
  exact src_vertical hj hb m x a

lemma ss_bound (hj : Large j) (hb : |b| ≤ 1) (m : ℤ) :
    |crossOp (src (W j)) (src (V j)) (summand j b m)| ≤
      4*(((W j:ℝ)+1)*(4*(2*budget (V j)))) := by
  unfold crossOp src
  refine border_bound _ _ _ (fun a _ => line_bound (by unfold W; omega) _ _ ?_)
  intro x _
  exact src_vertical hj hb m (x-2) a

lemma sum_border (w v : ℤ) (f : ℤ → ℤ → ℝ) :
    ∑ i ∈ Icc 0 w, border v (f i) = border v (fun y => ∑ i ∈ Icc 0 w, f i y) := by
  simp only [border,sum_add_distrib,sum_sub_distrib]

lemma st_bound (hj : Large j) (hb : |b| ≤ 1) (m : ℤ) :
    |crossOp (src (W j)) (tgt (V j)) (summand j b m)| ≤
      4*(4*(((V j:ℝ)+1)*(2*budget (W j)))) := by
  unfold crossOp src tgt
  refine border_bound _ _ _ ?_
  intro a _
  rw [sum_border (W j) (V j)
    (fun i y => ∑ d ∈ Icc 0 (V j), summand j b m (i-2) a y d)]
  refine border_bound _ _ _ ?_
  intro y _
  rw [sum_comm]
  refine line_bound (by unfold V; omega) _ _ ?_
  intro d _
  exact h_line hj hb m a y d

lemma population_area (j : ℕ) :
    2*(population j:ℝ) = ((W j:ℝ)+1)*((V j:ℝ)+1) := by
  unfold W V
  exact_mod_cast population_exact j

lemma Large.real (hj : Large j) : (10:ℝ)^55 ≤ W j ∧ (10:ℝ)^55 ≤ V j := by
  exact_mod_cast hj.2

lemma budget_le {n : ℤ} (hn : (10:ℝ)^55 ≤ n) : budget n ≤ ((n:ℝ)+1)/10^13 := by
  unfold budget; linarith

theorem remainder_bound (hj : Large j) (hb : |b| ≤ 1) {m : ℤ} (hm : Safe j m 40) :
    |remainder j b m| ≤ (population j:ℝ)/10^10 := by
  obtain ⟨hw,hv⟩ := hj.real
  have hw' : 0 ≤ (W j:ℝ)+1 := by linarith
  have hv' : 0 ≤ (V j:ℝ)+1 := by linarith
  have ha := mul_le_mul_of_nonneg_left (budget_le hw) hv'
  have hc := mul_le_mul_of_nonneg_left (budget_le hv) hw'
  have hd := mul_le_mul_of_nonneg_right hw hv'
  have he := population_area j
  have h₁ := ts_bound hj hb m
  have h₂ := ss_bound hj hb m
  have h₃ := st_bound hj hb m
  have h₄ := correction_bound hj.1 hm hb
  simp only [abs_le,remainder] at *
  constructor <;> linarith

end Separation.Square.InfiniteJumps.Grid
