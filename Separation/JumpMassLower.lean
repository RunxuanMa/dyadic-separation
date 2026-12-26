import Separation.JumpMassBounds

/-! # Lower density of the combined slope mass in every subinterval -/
noncomputable section
namespace Separation.Square.Jump
open Set JumpMesh
open scoped Classical

variable {n : ℕ} {A D a b u v κ C H δ d : ℝ}

private lemma in_event_window {W : Set ℝ} {t : ℝ} (ht : t ∈ eventsOn n W) : t ∈ W :=
  (Finset.mem_filter.mp ht).2

private lemma in_turn_window {W : Set ℝ} {t : ℝ}
    (ht : t ∈ (turn_finite n).toFinset.filter (· ∈ W)) : t ∈ W :=
  (Finset.mem_filter.mp ht).2

theorem Narrow.bounds (hn : 0 < n) (hd : 0 < d) (hH : 0 < H)
    (h : Narrow n d A D a b H) (hu : a ≤ u) (hv : v ≤ b) :
    let W := Ioo (u*d) (v*d)
    0 ≤ jumpWidth n (A*d) (D*d) W ∧ 0 ≤ turnWidth n (A*d) (D*d) W ∧
    jumpWidth n (A*d) (D*d) W*d/(n:ℝ)^2 ≤ ((eventsOn n W).card:ℝ)*(8*H/root n) := by
  intro W
  have hW : W ⊆ Ioo (a*d) (b*d) := Ioo_subset_Ioo
    (mul_le_mul_of_nonneg_right hu hd.le) (mul_le_mul_of_nonneg_right hv hd.le)
  have hr : 0 < root n := by unfold root;positivity
  refine ⟨Finset.sum_nonneg fun t ht => width_nonneg (h t (hW (in_event_window ht))),
    Finset.sum_nonneg fun t ht => width_nonneg (h t (hW (in_turn_window ht))),?_⟩
  have he : jumpWidth n (A*d) (D*d) W ≤
      ∑ _t ∈ eventsOn n W, 8*H*(1/root n)*(n:ℝ)^2/d :=
    Finset.sum_le_sum fun t ht => width_le (by positivity) (h t (hW (in_event_window ht)))
  rw [Finset.sum_const,nsmul_eq_mul] at he
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hd.le) (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp)

theorem Shape.sum_lower (h : Shape n d A D κ C H δ)
    (hi : Interior n A D a b δ) (hu : a ≤ u) (huv : u < v) (hv : v ≤ b) :
    let W := Ioo (u*d) (v*d)
    κ/4*(v-u) - (κ+6*C)/root n ≤
      (jumpWidth n (A*d) (D*d) W + turnWidth n (A*d) (D*d) W)*d/(n:ℝ)^2 := by
  intro W
  have hn : 0 < n := by have := h.many;omega
  have hd := h.pos
  have hC := h.err
  have hk := h.bend
  have hr : 0 < root n := by unfold root;positivity
  have hN := h.narrow hi
  have hW : W ⊆ Ioo (a*d) (b*d) := Ioo_subset_Ioo
    (mul_le_mul_of_nonneg_right hu hd.le) (mul_le_mul_of_nonneg_right hv hd.le)
  let w := (v-u)/2
  let x := (u+v)/2
  have hw : 0 < w := by unfold w;linarith
  have heq : v-u = 2*w := by unfold w;ring
  by_cases hbig : 1/root n ≤ w
  · have hl : A ≤ x-w := by unfold x w;linarith [hi.2.2.2.1]
    have hrr : x+w ≤ D := by unfold x w;linarith [hi.2.2.2.2]
    have h₁ := h.lower x w hw hl hrr
    rw [show x-w = u by unfold x w;ring,show x+w = v by unfold x w;ring] at h₁
    have h₂ := width_cover h.many (mul_pos h.start hd) h.endRoom
      (mul_le_mul_of_nonneg_right (by linarith [hi.2.2.2.1] : A ≤ u) hd.le)
      (m := x*d) (mul_lt_mul_of_pos_right (by unfold x;linarith) hd)
      (b := v*d) (mul_lt_mul_of_pos_right (by unfold x;linarith) hd)
      (mul_le_mul_of_nonneg_right (by linarith [hi.2.2.2.2] : v ≤ D) hd.le)
      (by unfold toll;positivity) (h.lower.mid_error hd hk) (fun t ht => hN t (hW ht))
    rw [show x*d-u*d = w*d by unfold x w;ring,show v*d-x*d = w*d by unfold x w;ring,
      ← sub_div,div_le_iff₀ (mul_pos hw hd)] at h₂
    have hcost : 6*(C/Real.sqrt n) ≤ (κ+6*C)/root n*w := by
      rw [← root_sq]
      have h' := mul_le_mul_of_nonneg_left hbig (show 0 ≤ (κ+6*C)/root n by positivity)
      refine le_trans ?_ h'
      field_simp
      linarith
    unfold toll at h₁ h₂
    rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)^2),heq]
    apply le_of_mul_le_mul_right _ hw
    change _ ≤ ((jumpWidth n (A*d) (D*d) W + _)*d)*w
    change _ ≤ (jumpWidth n (A*d) (D*d) W + turnWidth n (A*d) (D*d) W)*(w*d) at h₂
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hcost (sq_nonneg (n:ℝ))]
  obtain ⟨hj,ht,_⟩ := hN.bounds hn hd h.bound hu hv
  refine le_trans ?_ (div_nonneg (mul_nonneg (add_nonneg hj ht) hd.le) (sq_nonneg _))
  rw [sub_nonpos,le_div_iff₀ hr,heq]
  linarith only [mul_le_mul_of_nonneg_left (lt_of_not_ge ((div_le_iff₀ hr).not.mp hbig)).le hk.le,hk,hC]

end Separation.Square.Jump
