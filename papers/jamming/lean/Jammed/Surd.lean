import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Exact plane coordinates

Pairs of integers encode the order ℤ[√3]. Every finite Boolean test in this
development is checked by kernel reduction and interpreted over the reals.
Lengths in the planar modules are in units of 1/√8 of a disk diameter.
-/

namespace Jammed.Plane

abbrev Pt := ℝ × ℝ
abbrev Z := ℤ × ℤ
abbrev ZP := Z × Z

noncomputable def r : ℝ := Real.sqrt 3

theorem r_sq : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem r_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
theorem r_lo : 1 < r := by nlinarith [r_pos, r_sq]
theorem r_hi : r < 2 := by nlinarith [r_sq]

def zadd (x y : Z) : Z := (x.1 + y.1, x.2 + y.2)
def zneg (x : Z) : Z := (-x.1, -x.2)
def zsub (x y : Z) : Z := zadd x (zneg y)
def zmul (x y : Z) : Z := (x.1*y.1 + 3*x.2*y.2, x.1*y.2 + x.2*y.1)
def add (p q : ZP) : ZP := (zadd p.1 q.1, zadd p.2 q.2)
def sub (p q : ZP) : ZP := (zsub p.1 q.1, zsub p.2 q.2)
def sm (w : Z) (p : ZP) : ZP := (zmul w p.1, zmul w p.2)
def prod (p q : ZP) : Z := zadd (zmul p.1 q.1) (zmul p.2 q.2)
def gap (p q : ZP) : Z := prod (sub p q) (sub p q)
def det (p q : ZP) : Z := zsub (zmul p.1 q.2) (zmul p.2 q.1)
def zle (x y : Z) : Bool :=
  let a := (zsub y x).1
  let b := (zsub y x).2
  if 0 ≤ b then decide (0 ≤ a ∨ a*a ≤ 3*b*b)
  else decide (0 ≤ a ∧ 3*b*b ≤ a*a)
def apart (x : Z) : Bool := decide (x.1*x.1 ≠ 3*x.2*x.2)

noncomputable section
def ev (x : Z) : ℝ := x.1 + x.2*r
def point (p : ZP) : Pt := (ev p.1, ev p.2)
def dot (p q : Pt) : ℝ := p.1*q.1 + p.2*q.2
def dist2 (p q : Pt) : ℝ := (p.1-q.1)^2 + (p.2-q.2)^2
def cross (p q : Pt) : ℝ := p.1*q.2 - p.2*q.1

@[simp] theorem ev_add (x y : Z) : ev (zadd x y) = ev x + ev y := by
  simp [ev, zadd]; ring

@[simp] theorem ev_sub (x y : Z) : ev (zsub x y) = ev x - ev y := by
  simp [ev, zsub, zneg, zadd]; ring

@[simp] theorem ev_mul (x y : Z) : ev (zmul x y) = ev x * ev y := by
  simp [ev, zmul]
  linear_combination -(x.2:ℝ) * y.2 * r_sq

@[simp] theorem point_add (x y : ZP) : point (add x y) = point x + point y := by
  ext <;> simp [point, add]

@[simp] theorem point_sub (x y : ZP) : point (sub x y) = point x - point y := by
  ext <;> simp [point, sub]

@[simp] theorem ev_prod (x y : ZP) : ev (prod x y) = dot (point x) (point y) := by
  simp [prod, dot, point]

@[simp] theorem ev_gap (x y : ZP) : ev (gap x y) = dist2 (point x) (point y) := by
  simp [gap, dot, dist2, sq]

@[simp] theorem ev_det (x y : ZP) : ev (det x y) = cross (point x) (point y) := by
  simp [det, cross, point]

@[simp] theorem ev_zero : ev (0,0) = 0 := by simp [ev]
@[simp] theorem ev_one : ev (1,0) = 1 := by simp [ev]
@[simp] theorem ev_eight : ev (8,0) = 8 := by norm_num [ev]

theorem zle_sound {x y : Z} (h : zle x y = true) : ev x ≤ ev y := by
  rw [← sub_nonneg, ← ev_sub]
  generalize hd : zsub y x = z
  unfold zle at h
  rw [hd] at h
  let a : ℝ := z.1
  let b : ℝ := z.2
  have hsq : b*r*(b*r) = 3*b*b := by linear_combination b^2*r_sq
  change 0 ≤ a + b*r
  by_cases hb : 0 ≤ z.2
  · simp only [hb, if_true, decide_eq_true_eq] at h
    have hbr := mul_nonneg (show 0 ≤ b by dsimp [b]; exact_mod_cast hb) r_pos.le
    rcases h with ha | ha
    · exact add_nonneg (by dsimp [a]; exact_mod_cast ha) hbr
    · have h' : a*a ≤ 3*b*b := by dsimp [a,b]; exact_mod_cast ha
      by_contra! hn
      nlinarith only [hn, hbr, hsq, h']
  · simp only [hb, if_false, decide_eq_true_eq] at h
    have h' : 0 ≤ a ∧ 3*b*b ≤ a*a := by dsimp [a,b]; exact_mod_cast h
    by_contra! hn
    nlinarith only [hn, hsq, h'.1, h'.2]

theorem apart_sound {x : Z} (h : apart x = true) : ev x ≠ 0 := by
  have hn : (x.1:ℝ)*x.1 ≠ 3*(x.2:ℝ)*x.2 := by
    exact_mod_cast (of_decide_eq_true h : x.1*x.1 ≠ 3*x.2*x.2)
  intro he
  apply hn
  unfold ev at he
  linear_combination ((x.1:ℝ) - x.2*r)*he + (x.2:ℝ)^2*r_sq

theorem pin {p q v : Pt} (h : cross p q ≠ 0) (hp : dot p v = 0)
    (hq : dot q v = 0) : v = 0 := by
  ext
  · apply (mul_eq_zero.mp (show cross p q * v.1 = 0 by
      unfold cross; unfold dot at hp hq
      linear_combination q.2*hp - p.2*hq)).resolve_left h
  · apply (mul_eq_zero.mp (show cross p q * v.2 = 0 by
      unfold cross; unfold dot at hp hq
      linear_combination p.1*hq - q.1*hp)).resolve_left h

end
end Jammed.Plane
