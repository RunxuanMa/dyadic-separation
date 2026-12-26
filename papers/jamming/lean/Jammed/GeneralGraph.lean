import Jammed.GeneralPaths
import Jammed.GeneralConnectivity
import Jammed.GeneralRows
import Jammed.GeneralSegments
import Jammed.GeneralTriangles

/-! # The contact graph with named walls

This module links the graph itself to the active-list comparison and
physical radius theorems. A rigid graph admits no nonidentity endomorphism
sending balls to balls and fixing the wall vertices individually.
-/

noncomputable section
namespace Jammed
namespace WallGraph

variable {I J A : Type*} [Fintype A] {W U q p : ℝ}
  {x : I → A → ℝ} {y : I → A → ℝ} {z : J → A → ℝ}

theorem activeLE_iff : ActiveLE W q x U p y ↔
    ∀ v w, Adj W q x v w → Adj U p y v w := by
  constructor
  · intro h v w ha
    have wall (i : I) (b : Wall A) (hb : x i b.1 = side W b.2) :
        y i b.1 = side U b.2 := by
      rcases b with ⟨a, b⟩
      cases b
      · exact h.lo i a hb
      · exact h.hi i a hb
    rcases v with i | a <;> rcases w with j | b
    · exact ⟨ha.1, h.pair i j ha.1 ha.2⟩
    · exact wall i b ha
    · exact wall j a ha
    · exact ha
  · intro h
    exact ⟨fun i a hi => h (.inl i) (.inr (a, false)) hi,
      fun i a hi => h (.inl i) (.inr (a, true)) hi,
      fun i j hij hd => (h (.inl i) (.inl j) ⟨hij, hd⟩).2⟩

/-- Extend a map on balls by the identity on every named wall. -/
def extend (f : I → J) : Vertex I A → Vertex J A := Sum.map f id

theorem activeLE_of_map (f : I → J)
    (h : ∀ v w, Adj W q x v w → Adj U p z (extend f v) (extend f w)) :
    ActiveLE W q x U p (fun i => z (f i)) :=
  ⟨fun i a hi => h (.inl i) (.inr (a, false)) hi,
    fun i a hi => h (.inl i) (.inr (a, true)) hi,
    fun i j hij hd => (h (.inl i) (.inl j) ⟨hij, hd⟩).2⟩

/-- In particular there is no nontrivial automorphism fixing the walls. -/
theorem endomorphism_eq_id (hp : Feasible W q x) (hr : Rigid W q x) (hq : 0 < q)
    (f : I → I) (h : ∀ v w, Adj W q x v w → Adj W q x (extend f v) (extend f w)) :
    f = id := by
  have he := hr.eq_of_activeLE (activeLE_of_map f h) le_rfl le_rfl
  funext i
  change f i = i
  by_contra hn
  have hpos : 0 < DistSq x (f i) i := hq.trans_le (hp.sep _ _ hn)
  have hfi : x (f i) = x i := (congrFun he i).symm
  simp [DistSq, hfi] at hpos

end WallGraph

namespace Physical
open WallGraph

variable {I A : Type*} [Fintype A] {r s : ℝ} {x y : I → A → ℝ}

/-- The named graph for physical ball centres in the unit cube. -/
def graph (r : ℝ) (x : I → A → ℝ) :=
  Adj (1 - 2*r) ((2*r)^2) (center r x)

theorem included_iff_graph : Included r x s y ↔ ∀ v w, graph r x v w → graph s y v w := by
  constructor
  · exact fun h => activeLE_iff.mp h.activeLE
  · intro hg
    have h : ActiveLE (1 - 2*r) ((2*r)^2) (center r x) (1 - 2*s) ((2*s)^2)
        (center s y) := activeLE_iff.mpr hg
    constructor
    · intro i a ha
      exact sub_eq_zero.mp (h.lo i a (sub_eq_zero.mpr ha))
    · intro i a ha
      have he := h.hi i a (by unfold center; linarith only [ha])
      unfold center at he
      linarith only [he]
    · intro i j hij hd
      rw [← center_dist s]
      exact h.pair i j hij (by rw [center_dist]; exact hd)

/-- The same graph implies the same local maximum value, even with rattlers. -/
theorem radius_of_graph [Finite I] [Nonempty A] (hx : Packing r x) (hy : Packing s y)
    (hr : 0 ≤ r) (hw : r < 1/2) (hs : 0 ≤ s) (hu : s < 1/2)
    (h : LocalMaximum r x) (g : LocalMaximum s y) (he : graph r x = graph s y) :
    r = s :=
  same_radius hx hy hr hw hs hu h g
    (included_iff_graph.mpr (by rw [he]; exact fun _ _ hi => hi))
    (included_iff_graph.mpr (by rw [he]; exact fun _ _ hi => hi))

/-- At a strict maximum the named graph also determines all the centres. -/
theorem unique_of_graph [Finite I] [Nonempty A] (hx : Packing r x) (hy : Packing s y)
    (hr : 0 ≤ r) (hw : r < 1/2) (hs : 0 ≤ s) (hu : s < 1/2)
    (h : StrictMaximum r x) (g : LocalMaximum s y) (he : graph r x = graph s y) :
    r = s ∧ x = y :=
  same_radius_and_centers hx hy hr hw hs hu h g
    (included_iff_graph.mpr (by rw [he]; exact fun _ _ hi => hi))
    (included_iff_graph.mpr (by rw [he]; exact fun _ _ hi => hi))

end Physical
end Jammed
