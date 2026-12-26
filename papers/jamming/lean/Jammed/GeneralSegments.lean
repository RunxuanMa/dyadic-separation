import Jammed.General

/-! # Contact segments of an equal-ball packing

A point on a contact segment is within half a diameter of one endpoint
but is at least √3/2 diameters from every third centre. This estimate
rules out crossings of independent contact segments in any dimension.
-/

noncomputable section
namespace Jammed.WallGraph
open Finset

variable {I A : Type*} [Fintype A] {W q : ℝ} {x : I → A → ℝ}
  {i j k l : I} {t u : ℝ}

def chord (x : I → A → ℝ) (i j : I) (t : ℝ) (a : A) : ℝ :=
  (1-t)*x i a + t*x j a

def sq (z w : A → ℝ) : ℝ := ∑ a, (z a - w a)^2

theorem sq_chord (x : I → A → ℝ) (i j k : I) (t : ℝ) :
    sq (chord x i j t) (x k) =
      (1-t)*DistSq x i k + t*DistSq x j k - t*(1-t)*DistSq x i j := by
  simp only [chord, sq, DistSq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem sq_left (x : I → A → ℝ) (i j : I) (t : ℝ) :
    sq (chord x i j t) (x i) = t^2 * DistSq x i j := by
  rw [sq_chord, distSq_swap x j i, show DistSq x i i = 0 by simp [DistSq]]
  ring

theorem sq_right (x : I → A → ℝ) (i j : I) (t : ℝ) :
    sq (chord x i j t) (x j) = (1-t)^2 * DistSq x i j := by
  rw [sq_chord, show DistSq x j j = 0 by simp [DistSq]]
  ring

theorem far_from_third (hp : Feasible W q x) (he : DistSq x i j = q)
    (hi : i ≠ k) (hj : j ≠ k) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    3*q/4 ≤ sq (chord x i j t) (x k) := by
  rw [sq_chord, he]
  have h₁ := mul_le_mul_of_nonneg_left (hp.sep i k hi) (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left (hp.sep j k hj) ht.1
  have h₃ := mul_nonneg (sq_nonneg (t-1/2)) ((distSq_nonneg x i j).trans he.le)
  linarith only [h₁, h₂, h₃]

theorem near_endpoint (he : DistSq x i j = q) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sq (chord x i j t) (x i) ≤ q/4 ∨ sq (chord x i j t) (x j) ≤ q/4 := by
  rw [sq_left, sq_right, he]
  have hq := (distSq_nonneg x i j).trans he.le
  rcases le_total t (1/2) with hlo | hhi
  · left
    have h : t^2 ≤ 1/4 := by nlinarith only [hlo, ht.1]
    linarith only [mul_le_mul_of_nonneg_right h hq]
  · right
    have h : (1-t)^2 ≤ 1/4 := by nlinarith only [hhi, ht.2]
    linarith only [mul_le_mul_of_nonneg_right h hq]

/-- Segments of contacts with four distinct endpoints have no common point. -/
theorem disjoint_chords (hp : Feasible W q x) (hq : 0 < q)
    (he : DistSq x i j = q) (hf : DistSq x k l = q)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    chord x i j t ≠ chord x k l u := by
  intro h
  have h₁ := far_from_third hp he hik hjk ht
  have h₂ := far_from_third hp he hil hjl ht
  rw [h] at h₁ h₂
  rcases near_endpoint hf hu with h₃ | h₃ <;> linarith only [hq, h₁, h₂, h₃]

/-- Segments with just one common endpoint can only meet there. -/
theorem incident_chords (hp : Feasible W q x) (hq : 0 < q)
    (he : DistSq x i j = q) (hf : DistSq x i k = q) (hjk : j ≠ k)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (h : chord x i j t = chord x i k u) :
    t = 0 ∧ u = 0 := by
  have hsq := congrArg (fun z => sq z (x i)) h
  simp only [sq_left, he, hf] at hsq
  have htu : t = u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mul_right_cancel₀ hq.ne' hsq) with h' | h'
    · exact h'
    · linarith only [ht, hu, h']
  subst u
  suffices t = 0 from ⟨this, this⟩
  by_contra hn
  have hpos : 0 < DistSq x j k := hq.trans_le (hp.sep j k hjk)
  have heq : x j = x k := by
    funext a
    exact mul_left_cancel₀ hn (add_left_cancel (congrFun h a))
  simp [DistSq, heq] at hpos

end Jammed.WallGraph
