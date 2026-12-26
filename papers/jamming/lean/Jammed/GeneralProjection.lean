import Jammed.GeneralContacts

/-! # Projection tests for rigid packings

A ball that can move in a direction as far as its walls are concerned
must touch another ball strictly ahead in that direction. Translating a
contact-closed group tests incidence with each wall individually.
-/

noncomputable section
namespace Jammed
open Finset

variable {I A : Type*} [Fintype A] {W q : ℝ} {x : I → A → ℝ}

/-- Scalar projection times the length of the direction vector. -/
def projection (x : I → A → ℝ) (u : A → ℝ) (i : I) : ℝ := ∑ a, x i a * u a

theorem projection_neg (x : I → A → ℝ) (u : A → ℝ) (i : I) :
    projection x (-u) i = -projection x u i := by
  simp [projection, sum_neg_distrib]

theorem Rigid.exit (h : Rigid W q x) (i : I) (u : A → ℝ) (hn : u ≠ 0)
    (hl : ∀ a, x i a = 0 → 0 ≤ u a) (hu : ∀ a, x i a = W → u a ≤ 0) :
    ∃ j, i ≠ j ∧ DistSq x i j = q ∧ projection x u i < projection x u j := by
  classical
  by_contra! he
  let v := fun j : I => if j = i then u else 0
  have test (j : I) (hj : i ≠ j) (hd : DistSq x i j = q) : 0 ≤ PairRate x v i j := by
    simp only [PairRate, v, if_pos rfl, if_neg hj.symm, Pi.zero_apply, sub_zero, sub_mul,
      sum_sub_distrib]
    exact sub_nonneg.mpr (he j hj hd)
  have hv : Motion W q x v := by
    constructor
    · intro j a ha
      by_cases hj : j = i
      · subst j
        simpa [v] using hl a ha
      · simp [v, hj]
    · intro j a ha
      by_cases hj : j = i
      · subst j
        simpa [v] using hu a ha
      · simp [v, hj]
    · intro j k hjk hd
      by_cases hj : j = i
      · subst j
        exact test k hjk hd
      by_cases hk : k = i
      · subst k
        rw [pairRate_swap]
        exact test j hjk.symm ((distSq_swap x i j).trans hd)
      simp [PairRate, v, hj, hk]
  exact hn (by simpa [v] using congrFun (h.eq_zero hv) i)

namespace WallGraph

abbrev Wall (A : Type*) := A × Bool
abbrev Vertex (I A : Type*) := I ⊕ Wall A

def side (W : ℝ) (b : Bool) : ℝ := if b then W else 0

/-- The pair graph, the named wall incidences and the cross-polytope
graph on the walls. In the plane the latter graph is the outer four-cycle. -/
def Adj (W q : ℝ) (x : I → A → ℝ) : Vertex I A → Vertex I A → Prop
  | .inl i, .inl j => i ≠ j ∧ DistSq x i j = q
  | .inl i, .inr w => x i w.1 = side W w.2
  | .inr w, .inl i => x i w.1 = side W w.2
  | .inr w, .inr z => w.1 ≠ z.1

theorem adj_symm {v w : Vertex I A} (h : Adj W q x v w) : Adj W q x w v := by
  cases v <;> cases w
  · exact ⟨h.1.symm, (distSq_swap _ _ _).trans h.2⟩
  · exact h
  · exact h
  · exact Ne.symm h

/-- A nonempty group with no contacts to its complement reaches every wall. -/
theorem touches (hr : Rigid W q x) (P : I → Prop) {i : I} (hi : P i)
    (hp : ∀ j k, j ≠ k → DistSq x j k = q → (P j ↔ P k)) (w : Wall A) :
    ∃ j, P j ∧ x j w.1 = side W w.2 := by
  classical
  by_contra! he
  let c : ℝ := if w.2 then 1 else -1
  let v : I → A → ℝ := fun j a => if P j ∧ a = w.1 then c else 0
  have hv : Motion W q x v := by
    constructor
    · intro j a ha
      by_cases hh : P j ∧ a = w.1
      · rw [show v j a = c from if_pos hh]
        cases hb : w.2
        · exact (he j hh.1 (by simpa [side, hb, hh.2] using ha)).elim
        · simp [c, hb]
      · simp [v, hh]
    · intro j a ha
      by_cases hh : P j ∧ a = w.1
      · rw [show v j a = c from if_pos hh]
        cases hb : w.2
        · simp [c, hb]
        · exact (he j hh.1 (by simpa [side, hb, hh.2] using ha)).elim
      · simp [v, hh]
    · intro j k hjk hd
      simp [PairRate, v, hp j k hjk hd]
  have heq : c = 0 := by simpa [v, hi] using hr _ hv i w.1
  cases hb : w.2 <;> simp [c, hb] at heq

end WallGraph
end Jammed
