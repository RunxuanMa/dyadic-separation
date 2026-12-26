import Jammed.ReflectBase

/-! # The two wall coordinates and their inverse -/

noncomputable section
namespace Jammed.Plane.Reflect

def X (x : Pt) := x.1+x.2
def Y (x : Pt) := x.1-x.2
def UV (a b : ℝ) : Pt := ((a+b)/2,(a-b)/2)

theorem X_UV (a b : ℝ) : X (UV a b) = a := by
  simp only [X, UV]
  ring

theorem Y_UV (a b : ℝ) : Y (UV a b) = b := by
  simp only [Y, UV]
  ring

theorem UV_axes (x : Pt) : UV (X x) (Y x) = x := by
  apply Prod.ext <;> simp only [UV, X, Y] <;> ring

theorem axes_ext {x y : Pt} (hx : X x = X y) (hy : Y x = Y y) : x = y := by
  calc
    x = UV (X x) (Y x) := (UV_axes x).symm
    _ = UV (X y) (Y y) := by rw [hx, hy]
    _ = y := UV_axes y

theorem axes_zero {x : Pt} (hx : X x = 0) (hy : Y x = 0) : x = 0 := by
  apply axes_ext
  · simpa only [X, Prod.fst_zero, Prod.snd_zero, add_zero] using hx
  · simpa only [Y, Prod.fst_zero, Prod.snd_zero, sub_zero] using hy

theorem X_zero : X 0 = 0 := by simp [X]
theorem Y_zero : Y 0 = 0 := by simp [Y]

theorem axes_dot (x y v w : Pt) :
    (X y-X x)*(X w-X v) + (Y y-Y x)*(Y w-Y v) = 2 * dot (y-x) (w-v) := by
  simp only [X, Y, dot, Prod.fst_sub, Prod.snd_sub]
  ring

theorem axes_dist (x y : Pt) :
    (X y-X x)^2 + (Y y-Y x)^2 = 2 * dist2 x y := by
  simp only [X, Y, dist2]
  ring

theorem axes_close {x y : Pt} (h : dot (y-x) (y-x) = 1) :
    |X y-X x| < 2 ∧ |Y y-Y x| < 2 := by
  have e := axes_dot x y x y
  rw [h] at e
  constructor
  · rw [abs_lt]
    constructor <;> nlinarith only [e, sq_nonneg (Y y-Y x), sq_nonneg (X y-X x-2),
      sq_nonneg (X y-X x+2)]
  · rw [abs_lt]
    constructor <;> nlinarith only [e, sq_nonneg (X y-X x), sq_nonneg (Y y-Y x-2),
      sq_nonneg (Y y-Y x+2)]

end Jammed.Plane.Reflect
