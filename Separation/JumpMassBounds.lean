import Separation.JumpMass

/-! # Two-sided local bounds and the contribution of a single jump -/
noncomputable section
namespace Separation.Square.Jump
open Set JumpMesh

variable {n : ℕ} {A D a b u v κ C H δ ρ d w : ℝ}

def Interior (n : ℕ) (A D a b δ : ℝ) :=
  a < b ∧ 2*(1/root n) ≤ b-a ∧ b-a ≤ δ ∧ A ≤ a-(b-a) ∧ b+(b-a) ≤ D

def Narrow (n : ℕ) (d A D a b H : ℝ) :=
  ∀ t ∈ Ioo (a*d) (b*d), ∀ p ∈ supports n (A*d) (D*d) t,
    ∀ q ∈ supports n (A*d) (D*d) t, p-q ≤ 8*H*(1/root n)*(n:ℝ)^2/d

namespace Shape

variable (h : Shape n d A D κ C H δ)
include h

theorem narrow (hi : Interior n A D a b δ) : Narrow n d A D a b H := by
  obtain ⟨_,hmin,hmax,hl,hr⟩ := hi
  have hd := h.pos
  have hn : 0 < n := by have := h.many;omega
  have hw : 0 < 1/root n := by unfold root;positivity
  intro t ht p hp q hq
  have hl' := (lt_div_iff₀ hd).mpr ht.1
  have hr' := (div_lt_iff₀ hd).mpr ht.2
  obtain ⟨s,hs⟩ := h.span (x := t/d) (w := 1/root n) le_rfl
    (hmin.trans hmax) (by linarith) (by linarith)
  have ht' : t ∈ Icc ((t/d-1/root n)*d) ((t/d+1/root n)*d) := by
    rw [sub_mul,add_mul,div_mul_cancel₀ _ hd.ne']
    exact ⟨sub_le_self _ (by positivity),le_add_of_nonneg_right (by positivity)⟩
  rw [show 8*H*(1/root n)*(n:ℝ)^2/d = 2*(4*H*(1/root n)*(n:ℝ)^2/d) by ring]
  linarith only [(hs t ht' p hp).2,(hs t ht' q hq).1]

theorem sum_upper (hi : Interior n A D a b δ) (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    let W := Ioo (u*d) (v*d)
    (jumpWidth n (A*d) (D*d) W + turnWidth n (A*d) (D*d) W)*d/(n:ℝ)^2 ≤
      8*H*((v-u)/2 + 1/root n) := by
  intro W
  obtain ⟨_,hmin,hmax,hl,hr⟩ := hi
  have hd := h.pos
  have hn : 0 < n := by have := h.many;omega
  have hw : 0 < 1/root n := by unfold root;positivity
  let w := max ((v-u)/2) (1/root n)
  have hw' : 1/root n ≤ w := le_max_right _ _
  have hw₁ : (v-u)/2 ≤ w := le_max_left _ _
  have hw₂ : w ≤ (b-a)/2 := max_le (by linarith) (by linarith)
  have hw₃ : w ≤ (v-u)/2+1/root n := max_le (by linarith) (by linarith)
  obtain ⟨s,hs⟩ := h.span (x := (u+v)/2) hw' (by linarith) (by linarith) (by linarith)
  have hs' : W ⊆ Icc (((u+v)/2-w)*d) (((u+v)/2+w)*d) :=
    fun _ ht => ⟨(mul_le_mul_of_nonneg_right (by linarith : (u+v)/2-w ≤ u) hd.le).trans ht.1.le,
      ht.2.le.trans (mul_le_mul_of_nonneg_right (by linarith : v ≤ (u+v)/2+w) hd.le)⟩
  have hW : W ⊆ Icc (A*d) (D*d) :=
    fun _ ht => ⟨(mul_le_mul_of_nonneg_right (by linarith : A ≤ u) hd.le).trans ht.1.le,
      ht.2.le.trans (mul_le_mul_of_nonneg_right (by linarith : v ≤ D) hd.le)⟩
  have hH := h.bound
  have hwp := hw.trans_le hw'
  have hupp := combined_width_le (fun t ht => hs t (hs' ht))
    (by linarith [show 0 ≤ 4*H*w*(n:ℝ)^2/d by positivity]) hW
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hupp hd.le) (sq_nonneg _)).trans ?_
  rw [show (s+4*H*w*(n:ℝ)^2/d-(s-4*H*w*(n:ℝ)^2/d))*d/(n:ℝ)^2 = 8*H*w by field_simp;ring]
  exact mul_le_mul_of_nonneg_left hw₃ (by positivity)

end Shape
end Separation.Square.Jump
