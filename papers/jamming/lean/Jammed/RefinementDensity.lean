import Jammed.RefinementNet
import Jammed.RefinementBase
import Jammed.Spectrum

/-! # Scaling the side grid to physical disk radii -/

noncomputable section
namespace Jammed.Plane.Refinement
open Filter Jammed.Population

def kappa : ℝ := Real.pi / (4*L^2)
def radius (a : Pair) : ℝ := R' a.1 a.2

theorem reciprocal : H*alpha = 1 := by
  unfold H alpha
  linear_combination -r_sq

theorem radius_side (a : Pair) : radius a = 1/(2*(L*side a+1)) := by
  have he : Real.sqrt 2*((a.1:ℝ)*H+a.2) = L*side a := by
    unfold L side width
    linear_combination -(Real.sqrt 2)*(a.2:ℝ)*reciprocal
  rw [radius,R',he]

theorem side_eq {a b : Pair} (h : radius a = radius b) : side a = side b := by
  rw [radius_side,radius_side,one_div,one_div,inv_inj] at h
  apply mul_left_cancel₀ L_pos.ne'
  linarith only [h]

theorem kappa_pos : 0 < kappa := by
  have h := L_pos
  unfold kappa
  positivity

theorem fraction_eq {n : ℕ} (hn : 0 < n) (a : Pair) :
    fraction n (radius a) = profile kappa (coord (1/L) (Real.sqrt n) a) := by
  have hL := L_pos
  have hs : 0 ≤ side a := by
    unfold side width
    exact add_nonneg (Nat.cast_nonneg _) (mul_nonneg alpha_pos.le (Nat.cast_nonneg _))
  have h₁ : 0 < side a + 1/L := by positivity
  have h₂ : 0 < L*side a+1 := by positivity
  rw [fraction,radius_side,profile,coord,kappa,div_pow (side a+1/L),
    Real.sq_sqrt (Nat.cast_nonneg _)]
  field_simp
  ring

/-- Apply the binary choices only after separation by the geometric
realization. The linear count of compulsory cells is enough here. -/
theorem rich_event (hg : Geometry) {c : ℝ} (hc : c ≤ Real.log 2 / 120) :
    ∀ᶠ n : ℕ in atTop, ∀ m p a b : ℕ, 3 ≤ m → p ≤ m →
      (1/60:ℝ)*n ≤ Board.F m → a+b ≤ Board.H m →
      Board.base m + E m p + 4*a + 7*b = n → Rich n (R' m p) c := by
  filter_upwards [exponential_representatives (by norm_num : (0:ℝ) < 1/60)] with n he
  intro m p a b hm hp hF hh hpop
  have hg' := hg m p a b hm hp hh
  rw [hpop] at hg'
  obtain ⟨f,hi,hj⟩ := hg'
  have hb : (1/60:ℝ)*n ≤ ((Board.F m + b:ℕ):ℝ) :=
    hF.trans (by exact_mod_cast Nat.le_add_right (Board.F m) b)
  obtain ⟨R,hmem,hsep,hcard⟩ := he _ hb 1 f hi
  have hc' : c ≤ (1/60)*Real.log 2 / 2 := by linarith only [hc]
  refine ⟨R,?_,hsep,le_trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg n))) hcard⟩
  intro Y hY
  obtain ⟨t,rfl⟩ := hmem _ hY
  exact hj t

end Jammed.Plane.Refinement
