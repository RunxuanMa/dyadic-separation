import Jammed.AlphabetLocal

/-! # Removing sixty degrees from a counterclockwise contact

After this rotation the residual squared distance is at most 1/5.
The residual oriented area is positive if the first radius is strictly
less than the diameter. Both estimates are algebraic.
-/

noncomputable section
namespace Jammed.Plane.Alphabet

def turn (p : Pt) : Pt := ((p.1-r*p.2)/2,(r*p.1+p.2)/2)

theorem turn_dot (p q : Pt) : dot (turn p) (turn q) = dot p q := by
  simp only [turn,dot]
  linear_combination ((p.1*q.1+p.2*q.2)/4)*r_sq

theorem turn_cross (p q : Pt) : cross (turn p) (turn q) = cross p q := by
  simp only [turn,cross]
  linear_combination ((p.1*q.2-p.2*q.1)/4)*r_sq

theorem repeated_dot (n : ℕ) (p q : Pt) :
    dot (turn^[n] p) (turn^[n] q) = dot p q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',turn_dot,ih]

theorem repeated_cross (n : ℕ) (p q : Pt) :
    cross (turn^[n] p) (turn^[n] q) = cross p q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',turn_cross,ih]

theorem repeated_dist (n : ℕ) (p q : Pt) :
    dist2 (turn^[n] p) (turn^[n] q) = dist2 p q := by
  rw [dist_expand,repeated_dot,repeated_dot,repeated_dot,← dist_expand]

private theorem turn_twice (p : Pt) :
    turn (turn p) = ((-p.1-r*p.2)/2,(r*p.1-p.2)/2) := by
  ext <;> simp only [turn]
  · linear_combination -(p.1/4)*r_sq
  · linear_combination -(p.2/4)*r_sq

private theorem turn_three (p : Pt) : turn (turn (turn p)) = -p := by
  rw [turn_twice p]
  ext <;> simp only [turn,Prod.fst_neg,Prod.snd_neg]
  · linear_combination -(p.1/4)*r_sq
  · linear_combination -(p.2/4)*r_sq

theorem turn_six (p : Pt) : turn^[5] (turn p) = p := by
  change turn (turn (turn (turn (turn (turn p))))) = p
  rw [turn_three p,turn_three,neg_neg]

private theorem estimate {x y d z : ℝ}
    (hx : 20/3 ≤ x ∧ x ≤ 8) (hy : 20/3 ≤ y ∧ y ≤ 8)
    (hz : 0 < z) (hd : x+y-2*d = 8) (hp : d^2 + z^2 = x*y) :
    x+y-d-r*z ≤ 1/5 := by
  have h₁ := pow_le_pow_left₀ (sub_nonneg.mpr hx.2)
    (show 8-x ≤ 4/3 by linarith only [hx.1]) 2
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hy.2)
    (show 8-y ≤ 4/3 by linarith only [hy.1]) 2
  have he : 3*z^2 - (x+y-d-1/5)^2 =
      24/5-1/25-((8-x)+(8-y))/5-(8-x)^2-(8-y)^2+(8-x)*(8-y) := by
    rw [show d = (x+y-8)/2 by linarith only [hd]] at hp ⊢
    linear_combination 3*hp
  have h₃ := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  have hle : x+y-d-1/5 ≤ r*z := by
    apply le_of_sq_le_sq _ (mul_pos r_pos hz).le
    rw [mul_pow,r_sq]
    linarith only [he,h₁,h₂,h₃,hx.1,hy.1]
  linarith only [hle]

theorem Link.close {p q : Pt} (h : Link p q) : dist2 (turn p) q ≤ 1/5 := by
  have he : 2*dot (turn p) q = dot p q + r*cross p q := by
    simp only [turn,dot,cross]
    ring
  have hd := h.gap
  rw [dist_expand] at hd
  rw [dist_expand,turn_dot,he]
  have hs := estimate h.left h.right h.orient hd (polar p q)
  linarith only [hs]

theorem Link.strict {p q : Pt} (h : Link p q) (hp : dot p p < 8) :
    0 < cross (turn p) q := by
  have hd := h.gap
  rw [dist_expand] at hd
  have hl := (contact_dot h.left h.right h.gap).1
  have h₁ : 2*dot p q ≤ dot p p := by linarith only [hd,h.right.2]
  have h₂ : 2*dot p q < dot q q := by linarith only [hd,hp]
  have hprod : (2*dot p q)^2 < dot p p * dot q q := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right h₁ (by linarith only [hl])).trans_lt
      (mul_lt_mul_of_pos_left h₂ (by linarith only [h.left.1]))
  have he : r*dot p q < cross p q := by
    by_contra! hn
    have hsq := pow_le_pow_left₀ h.orient.le hn 2
    rw [mul_pow,r_sq] at hsq
    linarith only [hprod,polar p q,hsq]
  rw [show cross (turn p) q = (cross p q-r*dot p q)/2 by simp only [turn,dot,cross]; ring]
  linarith only [he]

theorem Link.weak {p q : Pt} (h : Link p q) : 0 ≤ cross (turn p) q := by
  have hd := h.gap
  rw [dist_expand] at hd
  have hl := (contact_dot h.left h.right h.gap).1
  have h₁ : 2*dot p q ≤ dot p p := by linarith only [hd,h.right.2]
  have h₂ : 2*dot p q ≤ dot q q := by linarith only [hd,h.left.2]
  have hprod : (2*dot p q)^2 ≤ dot p p * dot q q := by
    rw [sq]
    exact mul_le_mul h₁ h₂ (by linarith only [hl]) (norm_nonneg p)
  have he : r*dot p q ≤ cross p q := by
    apply le_of_sq_le_sq _ h.orient.le
    rw [mul_pow,r_sq]
    linarith only [hprod,polar p q]
  rw [show cross (turn p) q = (cross p q-r*dot p q)/2 by simp only [turn,dot,cross]; ring]
  linarith only [he]

end Jammed.Plane.Alphabet
