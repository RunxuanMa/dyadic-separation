import Jammed.GeneralPlane
import Mathlib.Data.Finset.Max

/-! # Components after deleting vertices of the named-wall graph

Suppose a ball was deleted. A component disjoint from surviving walls
would have a strict exit from an extremum of a projection. Choosing the
sign of the projection puts that extremum at least as far out as all
deleted balls, so the exit cannot occur.
-/

noncomputable section
namespace Jammed.WallGraph
open Finset
open scoped Classical

variable {I A : Type*} [Fintype A] {W q : ℝ} {x : I → A → ℝ}
  {D : Finset (Vertex I A)} {P : Vertex I A → Prop}

/-- A predicate constant on every surviving edge. -/
def Along (W q : ℝ) (x : I → A → ℝ) (D : Finset (Vertex I A)) (P : Vertex I A → Prop) : Prop :=
  ∀ v w, v ∉ D → w ∉ D → Adj W q x v w → (P v ↔ P w)

theorem Along.same (h : Along W q x D P) (z : Vertex I A) :
    Along W q x D (fun v => P v ↔ P z) := by
  intro v w hv hw he
  exact iff_congr (h v w hv hw he) Iff.rfl

/-- With all balls retained, any ball agrees with every surviving wall. -/
theorem Along.of_balls (h : Along W q x D P) (hr : Rigid W q x)
    (hb : ∀ i, Sum.inl i ∉ D) (i : I) (w : Wall A) (hw : Sum.inr w ∉ D) :
    P (.inl i) ↔ P (.inr w) := by
  have pair (j k : I) (hjk : j ≠ k) (hd : DistSq x j k = q) :
      (P (.inl j) ↔ P (.inl i)) ↔ (P (.inl k) ↔ P (.inl i)) :=
    h.same (.inl i) _ _ (hb j) (hb k) ⟨hjk, hd⟩
  obtain ⟨j, hj, he⟩ := touches hr (fun j => P (.inl j) ↔ P (.inl i)) (i := i) Iff.rfl pair w
  exact hj.symm.trans (h _ _ (hb j) hw he)

variable [Fintype I] {u : A → ℝ} {s : ℝ} {i : I}

private theorem Along.wall_ahead (h : Along W q x D P) (hr : Rigid W q x)
    (hp : Plane x D u s) (hi : Sum.inl i ∉ D) (hi' : P (.inl i))
    (hs : s ≤ projection x u i) : ∃ w, Sum.inr w ∉ D ∧ P (.inr w) := by
  by_contra! hn
  let S := univ.filter (fun j : I => Sum.inl j ∉ D ∧ P (.inl j))
  have him : i ∈ S := mem_filter.mpr ⟨mem_univ _, hi, hi'⟩
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image (projection x u) ⟨i, him⟩
  obtain ⟨hj₀, hj₁⟩ := (mem_filter.mp hj).2
  have wall (w : Wall A) (hw : x j w.1 = side W w.2) : u w.1 = 0 := by
    apply hp.wall w
    by_contra h'
    exact hn w h' ((h _ _ hj₀ h' hw).mp hj₁)
  obtain ⟨k, hjk, hd, hgt⟩ := hr.exit j u hp.normal
    (fun a ha => (wall (a, false) ha).ge)
    (fun a ha => (wall (a, true) ha).le)
  have hk : Sum.inl k ∉ D := by
    intro hk
    exact hgt.not_ge ((hp.ball k hk).le.trans (hs.trans (hmax i him)))
  have hk' : P (.inl k) := (h _ _ hj₀ hk ⟨hjk, hd⟩).mp hj₁
  exact hgt.not_ge (hmax k (mem_filter.mpr ⟨mem_univ _, hk, hk'⟩))

/-- Every surviving vertex has the same predicate value as some surviving
wall whenever the affine projection test holds for the deleted vertices. -/
theorem Along.at_wall (h : Along W q x D P) (hr : Rigid W q x)
    (hp : Plane x D u s) {v : Vertex I A} (hv : v ∉ D) :
    ∃ w, Sum.inr w ∉ D ∧ (P (.inr w) ↔ P v) := by
  rcases v with i | w
  · rcases le_total s (projection x u i) with hi | hi
    · exact (h.same (.inl i)).wall_ahead hr hp hv Iff.rfl hi
    · exact (h.same (.inl i)).wall_ahead hr hp.neg hv Iff.rfl
        (by rw [projection_neg]; exact neg_le_neg hi)
  · exact ⟨w, hv, Iff.rfl⟩

end Jammed.WallGraph
