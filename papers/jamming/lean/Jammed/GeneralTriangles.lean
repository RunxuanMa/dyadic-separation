import Jammed.GeneralProjection

/-! # Triangle incidences at a degree-three ball

For every neighbour of a ball there is a different neighbour not adjacent
to it. Consequently a degree-three ball lies on at most one triangle, even
when triangles are counted without regard to a planar embedding.
-/

noncomputable section
namespace Jammed.WallGraph
open Finset

variable {I A : Type*} [Fintype A] {W q : ℝ} {x : I → A → ℝ} {i : I}

private theorem projection_distance (x : I → A → ℝ) (i j k : I) :
    DistSq x j k = DistSq x i k + DistSq x i j +
      2 * (projection x (x i - x j) k - projection x (x i - x j) i) := by
  simp only [DistSq, projection, Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem ball_witness (hr : Rigid W q x) (hq : 0 < q) {j : I}
    (h : Adj W q x (.inl i) (.inl j)) :
    ∃ w, Adj W q x (.inl i) w ∧ w ≠ .inl j ∧ ¬ Adj W q x (.inl j) w := by
  by_cases hw : ∀ w : Wall A, x i w.1 = side W w.2 → x j w.1 = side W w.2
  · have hn : (x i - x j) ≠ 0 := by
      intro hz
      have he := h.2
      simp [DistSq, sub_eq_zero.mp hz] at he
      exact hq.ne he
    obtain ⟨k, hik, hd, hg⟩ := hr.exit i (x i - x j) hn
      (fun a ha => sub_nonneg.mpr ((hw (a,false) ha).le.trans ha.ge))
      (fun a ha => sub_nonpos.mpr (ha.le.trans (hw (a,true) ha).ge))
    have hgt : q < DistSq x j k := by
      rw [projection_distance x i, hd, h.2]
      linarith only [hq, hg]
    refine ⟨.inl k, ⟨hik, hd⟩, ?_, fun hk => hgt.ne' hk.2⟩
    intro he
    obtain rfl : k = j := Sum.inl.inj he
    have hz : DistSq x k k = 0 := by simp [DistSq]
    exact (hq.trans hgt).ne hz.symm
  · push_neg at hw
    obtain ⟨w, hi, hj⟩ := hw
    exact ⟨.inr w, hi, by simp, hj⟩

private theorem wall_witness (hr : Rigid W q x) (hW : 0 < W) {z : Wall A}
    (h : Adj W q x (.inl i) (.inr z)) :
    ∃ w, Adj W q x (.inl i) w ∧ w ≠ .inr z ∧ ¬ Adj W q x (.inr z) w := by
  classical
  let c : ℝ := if z.2 then -1 else 1
  let u : A → ℝ := fun a => if a = z.1 then c else 0
  have hn : u ≠ 0 := by
    intro he
    have hc := congrFun he z.1
    cases hb : z.2 <;> simp [u, c, hb] at hc
  have hi : x i z.1 = side W z.2 := h
  have hl (a : A) (ha : x i a = 0) : 0 ≤ u a := by
    by_cases he : a = z.1
    · subst a
      cases hb : z.2
      · simp [u, c, hb]
      · simp [side, hb, ha, hW.ne] at hi
    · simp [u, he]
  have hu (a : A) (ha : x i a = W) : u a ≤ 0 := by
    by_cases he : a = z.1
    · subst a
      cases hb : z.2
      · simp [side, hb, ha, hW.ne'] at hi
      · simp [u, c, hb]
    · simp [u, he]
  obtain ⟨j, hij, hd, hg⟩ := hr.exit i u hn hl hu
  refine ⟨.inl j, ⟨hij, hd⟩, by simp, ?_⟩
  intro he
  have hj : x j z.1 = side W z.2 := he
  simp [projection, u, hi, hj] at hg

/-- A neighbour cannot be adjacent to all other neighbours of a ball. -/
theorem missing_neighbour (hr : Rigid W q x) (hW : 0 < W) (hq : 0 < q)
    {v : Vertex I A} (h : Adj W q x (.inl i) v) :
    ∃ w, Adj W q x (.inl i) w ∧ w ≠ v ∧ ¬ Adj W q x v w := by
  rcases v with j | z
  · exact ball_witness hr hq h
  · exact wall_witness hr hW h

/-- Two triangles through a common edge are impossible if the centre
vertex has at most three neighbours. -/
theorem no_double_triangle (hr : Rigid W q x) (hW : 0 < W) (hq : 0 < q)
    {a b c : Vertex I A} (ha : Adj W q x (.inl i) a)
    (hs : ∀ v, Adj W q x (.inl i) v → v = a ∨ v = b ∨ v = c) :
    ¬ (Adj W q x a b ∧ Adj W q x a c) := by
  rintro ⟨hab, hac⟩
  obtain ⟨w, hw, hn, hm⟩ := missing_neighbour hr hW hq ha
  rcases hs w hw with rfl | rfl | rfl
  · exact hn rfl
  · exact hm hab
  · exact hm hac

end Jammed.WallGraph
