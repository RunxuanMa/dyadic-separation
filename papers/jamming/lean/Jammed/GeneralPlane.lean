import Jammed.GeneralProjection
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.Prod

/-! # A hyperplane through the deleted centres

Up to d prescribed incidences can be imposed on an affine functional
in dimension d. Deleted balls lie in its zero set and deleted walls have
zero normal derivative. The normal is nonzero if a ball was deleted.
-/

noncomputable section
namespace Jammed.WallGraph
open Finset Module

variable {I A : Type*} [Fintype A] {x : I → A → ℝ} {D : Finset (Vertex I A)}
  {u : A → ℝ} {s : ℝ}

structure Plane (x : I → A → ℝ) (D : Finset (Vertex I A)) (u : A → ℝ) (s : ℝ) : Prop where
  normal : u ≠ 0
  ball : ∀ i, Sum.inl i ∈ D → projection x u i = s
  wall : ∀ w, Sum.inr w ∈ D → u w.1 = 0

theorem Plane.neg (h : Plane x D u s) : Plane x D (-u) (-s) := by
  constructor
  · exact neg_ne_zero.mpr h.normal
  · intro i hi
    rw [projection_neg, h.ball i hi]
  · intro w hw
    simp [h.wall w hw]

private def incidence (x : I → A → ℝ) (z : (A → ℝ) × ℝ) : Vertex I A → ℝ
  | .inl i => projection x z.1 i - z.2
  | .inr w => z.1 w.1

private def constraints (x : I → A → ℝ) (D : Finset (Vertex I A)) :
    ((A → ℝ) × ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun z e := incidence x z e.val
  map_add' z z' := by
    funext e
    rcases e with ⟨i | w, _⟩
    · simp only [incidence, projection, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
        sum_add_distrib]
      ring
    · rfl
  map_smul' c z := by
    funext e
    rcases e with ⟨i | w, _⟩
    · simp only [incidence, projection, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply, mul_sub, mul_sum, mul_left_comm]
    · rfl

/-- A common projection level for all deleted balls in a direction tangent
to every deleted wall, under the dimension bound on the deletion set. -/
theorem exists_plane (x : I → A → ℝ) (hD : D.card ≤ Fintype.card A)
    (hb : ∃ i, Sum.inl i ∈ D) : ∃ u s, Plane x D u s := by
  have hdim : finrank ℝ (D → ℝ) < finrank ℝ ((A → ℝ) × ℝ) := by
    rw [finrank_prod, finrank_pi, finrank_pi, finrank_self, Fintype.card_coe]
    exact Nat.lt_succ_of_le hD
  obtain ⟨⟨v, t⟩, hz, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := constraints x D) hdim)
  have he := LinearMap.mem_ker.mp hz
  have hbal (i : I) (hi : Sum.inl i ∈ D) : projection x v i = t :=
    sub_eq_zero.mp (congrFun he ⟨.inl i, hi⟩)
  refine ⟨v, t, ?_, hbal, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := hb
    have ht : t = 0 := by simpa [projection, h] using (hbal i hi).symm
    exact hn (Prod.ext h ht)
  · intro w hw
    exact congrFun he ⟨.inr w, hw⟩

end Jammed.WallGraph
