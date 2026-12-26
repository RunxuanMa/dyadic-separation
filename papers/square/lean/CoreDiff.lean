import LowArc

/-! Control of the clipped residual on each interior by a chain of overlapping arcs. -/
noncomputable section
namespace Separation.Square.InfiniteJumps.Grid

open Finset Filter
variable {j : ℕ} {p : Params j} {f : ℤ → ℝ} {s : Stairs j} {B b D ε : ℝ}
variable {E M : ℝ} {v : ℤ → ℝ}

lemma chain_bound {v : ℤ → ℝ} {x y a : ℤ} (ha : 0 < a)
    (hs : ∀ i l, x ≤ i → i ≤ l → l ≤ y → l-i ≤ a → v l-v i ≤ E)
    (n : ℕ) {z : ℤ} (hz : x ≤ z) (hu : z ≤ y) (hn : z-x ≤ n*a) :
    v z-v x ≤ n*E := by
  induction n generalizing z with
  | zero =>
    simp only [Nat.cast_zero,zero_mul] at hn ⊢
    rw [show z=x by omega,sub_self]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    let i := max x (z-a)
    have h : x ≤ i ∧ i ≤ z ∧ z-i ≤ a ∧ i-x ≤ n*a := by
      have := mul_nonneg (Int.natCast_nonneg n) ha.le
      unfold i; rw [max_def]; split <;> omega
    linarith [ih h.1 (by omega) h.2.2.2,hs i z h.1 h.2.1 hu h.2.2.1]

namespace Scale
variable (h : Scale p B f b s D) (hm : D ≤ M) (hr : Feedback p f s (truncRem p f b s M) E)
include h hm hr

lemma nearby {x y : ℤ} (hx : Interior s (tick j) x) (hy : Interior s (tick j) y)
    (he : s.q x = s.q y) (hd : y-x ≤ 80*tick j) :
    remMass p f b s y - remMass p f b s x ≤ 100002*E := by
  obtain ⟨m,ha⟩ := h.spaced.local_arc hx hy he hd
  obtain ⟨i,hl,hu,hq⟩ := h.spaced.local_sample (h.trunc_per M) hr.nonneg (h.low_contract hm hr) m
  obtain ⟨h₁,h₂,h₃,h₄,ho⟩ := ha i hl hu
  have hs := hr.trunc_drop h.spaced h₁ h₃
  have ht := hr.trunc_drop h.spaced h₂ h₄.symm
  rw [h.exact_core hm hx] at hs
  rw [h.exact_core hm hy] at ht
  linarith [h.quad_le (h.trunc_per M) ho]

lemma in_order {x y : ℤ} (hx : Interior s (tick j) x) (hy : Interior s (tick j) y)
    (he : s.q x = s.q y) (hxy : x ≤ y) :
    remMass p f b s y - remMass p f b s x ≤ 400008*E := by
  have hq (i : ℤ) (hi : x ≤ i) (hu : i ≤ y) := s.between hi hu he.symm
  have hc (i : ℤ) (hi : x ≤ i) (hu : i ≤ y) : Interior s (tick j) i := by
    unfold Interior at *
    rw [hq i hi hu,he]; rw [he] at hx; omega
  have hs (i l : ℤ) (hi : x ≤ i) (hl : i ≤ l) (hu : l ≤ y) (hd : l-i ≤ 80*tick j) :=
    h.nearby hm hr (hc i hi (by omega)) (hc l (by omega) hu)
      ((hq i hi (by omega)).trans (hq l (by omega) hu).symm) hd
  have ht := h.spaced.many
  have hg := h.spaced.gap (s.q y-1)
  rw [sub_add_cancel] at hg
  have hw := h.spaced.wid
  have hn : y-x ≤ ((4:ℕ):ℤ)*(80*tick j) := by
    unfold Interior at hx hy; rw [he] at hx; norm_num; omega
  have hh := chain_bound (by omega) hs 4 hxy le_rfl hn
  norm_num at hh; linarith

lemma core_diff {x y : ℤ} (hx : Interior s (tick j) x) (hy : Interior s (tick j) y)
    (he : s.q x = s.q y) :
    remMass p f b s y - remMass p f b s x ≤ 400008*E := by
  rcases le_total x y with hxy|hxy
  · exact h.in_order hm hr hx hy he hxy
  linarith [hr.drop h.spaced b hxy he.symm,hr.nonneg]

end Scale

end Separation.Square.InfiniteJumps.Grid
