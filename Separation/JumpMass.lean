import Separation.JumpSpan
import Separation.JumpWidthUpper
import Separation.JumpBand

/-! # Normalized masses of supporting slopes of jumps and continuous turns

The slope unit is n²/d. Both masses use the same fixed support band,
including when the observation window varies.
-/
noncomputable section
namespace Separation.Square.Jump
open Set JumpMesh
open scoped Classical

def jumpWidth (n : ℕ) (A D : ℝ) (W : Set ℝ) :=
  ∑ t ∈ eventsOn n W, width n A D t

def jumpMass (ρ : ℝ) (n : ℕ) (A D u v : ℝ) :=
  let d := step ρ n
  jumpWidth n (A*d) (D*d) (spacingWindow ρ n u v) * d / (n:ℝ)^2

def turnMass (ρ : ℝ) (n : ℕ) (A D u v : ℝ) :=
  let d := step ρ n
  turnWidth n (A*d) (D*d) (spacingWindow ρ n u v) * d / (n:ℝ)^2

variable {n : ℕ} {A D l r κ C H δ x d w : ℝ}

lemma combined_width_le {W : Set ℝ}
    (h : ∀ t ∈ W, ∀ p ∈ supports n A D t, l ≤ p ∧ p ≤ r)
    (hl : l ≤ r) (hW : W ⊆ Icc A D) :
    jumpWidth n A D W + turnWidth n A D W ≤ r-l := by
  let E := eventsOn n W
  let T := (turn_finite n).toFinset.filter (· ∈ W)
  have ht (t) (h' : t ∈ E ∪ T) : t ∈ W :=
    (Finset.mem_union.mp h').elim (fun h₁ => (Finset.mem_filter.mp h₁).2)
      (fun h₂ => (Finset.mem_filter.mp h₂).2)
  have hd : Disjoint E T := by
    refine Finset.disjoint_left.mpr fun t h₁ h₂ => ?_
    have hE : Event n t := (Set.Finite.mem_toFinset (event_finite n)).mp (Finset.mem_filter.mp h₁).1
    have hT : Turn n t := (Set.Finite.mem_toFinset (turn_finite n)).mp (Finset.mem_filter.mp h₂).1
    exact hE.not_continuous hT.2.2.1
  change (∑ t ∈ E, width n A D t) + ∑ t ∈ T, width n A D t ≤ _
  rw [← Finset.sum_union hd]
  refine sum_extents_le _ (supports n A D) hl (fun t h' => h t (ht t h')) ?_
  intro t h₁ u h₂ htu p hp q hq
  exact supports_antitone (hW (ht _ h₁)) (hW (ht _ h₂)) htu hp hq

structure Shape (n : ℕ) (d A D κ C H δ : ℝ) : Prop where
  many : 2 ≤ n
  pos : 0 < d
  start : 0 < A
  endRoom : Room n (D*d)
  bend : 0 < κ
  err : 0 < C
  bound : 0 < H
  lower : Curve n d A D κ C
  upper : Ceiling n d A D C H δ

namespace Shape

variable (h : Shape n d A D κ C H δ)
include h

theorem span (hw : 1/root n ≤ w) (hw' : 2*w ≤ δ)
    (hl : A ≤ x-2*w) (hr : x+2*w ≤ D) :
    ∃ s : ℝ, ∀ t ∈ Icc ((x-w)*d) ((x+w)*d), ∀ p ∈ supports n (A*d) (D*d) t,
      s-4*H*w*(n:ℝ)^2/d ≤ p ∧ p ≤ s+4*H*w*(n:ℝ)^2/d := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.many
  have hd := h.pos
  have hw₀ : 0 < w := lt_of_lt_of_le (by unfold root;positivity) hw
  have he : 0 ≤ toll n C := by have := h.err;unfold toll; positivity
  have hc := h.upper x (2*w) (by linarith) hw' hl hr
  refine ⟨(value n ((x+2*w)*d)-value n ((x-2*w)*d))/((x+2*w)*d-(x-2*w)*d),?_⟩
  intro t ht p hp
  have hs := secant_span h.many (mul_pos h.start hd) h.endRoom he (h.lower.mid_error hd h.bend)
    (mul_le_mul_of_nonneg_right hl hd.le) (mul_le_mul_of_nonneg_right hr hd.le)
    (by linarith [mul_pos hw₀ hd]) (by ring) hc (mul_pos hw₀ hd)
    (by linarith [ht.1]) (by linarith [ht.2]) hp
  rw [show H*(2*w)^2*(n:ℝ)^2/(w*d) = 4*H*w*(n:ℝ)^2/d by field_simp;ring] at hs
  exact hs

end Shape
end Separation.Square.Jump
