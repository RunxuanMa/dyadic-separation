import Jammed.GeneralWallClosure
import Mathlib.Logic.Relation

/-! # Vertex connectivity of the named-wall graph

The contact graph with the wall graph adjoined remains connected after
any d vertex deletions in dimension d ≥ 2. In particular the planar graph
with the four-cycle adjoined is 3-connected.
-/

noncomputable section
namespace Jammed.WallGraph
open Finset Relation
open scoped Classical

variable {I A : Type*} [Fintype A] {W q : ℝ} {x : I → A → ℝ}
  {D : Finset (Vertex I A)} {P : Vertex I A → Prop} {v w : Vertex I A}

private theorem wall_exists (hd : 2 ≤ Fintype.card A) (hD : D.card ≤ Fintype.card A) :
    ∃ z, Sum.inr z ∉ D := by
  let S := (univ : Finset (Wall A)).image (Sum.inr (α := I))
  have hc : S.card = Fintype.card A * 2 := by
    unfold S
    rw [card_image_of_injective _ Sum.inr_injective, card_univ,
      Fintype.card_prod, Fintype.card_bool]
  obtain ⟨z, hz, hf⟩ := exists_mem_notMem_of_card_lt_card (show D.card < S.card by omega)
  obtain ⟨z, _, rfl⟩ := mem_image.mp hz
  exact ⟨z, hf⟩

private theorem other_wall_exists (hd : 2 ≤ Fintype.card A) (hD : D.card ≤ Fintype.card A)
    (hb : ∃ i, Sum.inl i ∈ D) (a : A) :
    ∃ z, Sum.inr z ∉ D ∧ z.1 ≠ a := by
  obtain ⟨i, hi⟩ := hb
  let S := ((univ.erase a) ×ˢ (univ : Finset Bool)).image (Sum.inr (α := I))
  have hc : S.card = (Fintype.card A - 1) * 2 := by
    unfold S
    rw [card_image_of_injective _ Sum.inr_injective, card_product,
      card_erase_of_mem (mem_univ a), card_univ, card_univ, Fintype.card_bool]
  have hlt : (D.erase (.inl i)).card < S.card := by
    rw [card_erase_of_mem hi, hc]
    omega
  obtain ⟨z, hz, hf⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨z, hz', rfl⟩ := mem_image.mp hz
  exact ⟨z, fun h => hf (mem_erase.mpr ⟨by simp, h⟩), (mem_erase.mp (mem_product.mp hz').1).1⟩

private theorem Along.walls (h : Along W q x D P) (hd : 2 ≤ Fintype.card A)
    (hD : D.card ≤ Fintype.card A) (hb : ∃ i, Sum.inl i ∈ D)
    {y z : Wall A} (hy : Sum.inr y ∉ D) (hz : Sum.inr z ∉ D) :
    P (.inr y) ↔ P (.inr z) := by
  by_cases he : y.1 = z.1
  · obtain ⟨u, hu, hne⟩ := other_wall_exists hd hD hb y.1
    exact (h _ _ hy hu hne.symm).trans (h _ _ hu hz (he ▸ hne : u.1 ≠ z.1))
  · exact h _ _ hy hz he

variable [Finite I] [Nonempty I]

theorem Along.constant (h : Along W q x D P) (hr : Rigid W q x)
    (hd : 2 ≤ Fintype.card A) (hD : D.card ≤ Fintype.card A) (hv : v ∉ D) (hw : w ∉ D) :
    P v ↔ P w := by
  letI := Fintype.ofFinite I
  by_cases hb : ∃ i, Sum.inl i ∈ D
  · obtain ⟨u, s, hp⟩ := exists_plane x hD hb
    obtain ⟨y, hy, hy'⟩ := h.at_wall hr hp hv
    obtain ⟨z, hz, hz'⟩ := h.at_wall hr hp hw
    exact hy'.symm.trans ((h.walls hd hD hb hy hz).trans hz')
  · push_neg at hb
    obtain ⟨z, hz⟩ := wall_exists hd hD
    obtain ⟨i⟩ := ‹Nonempty I›
    have same (t : Vertex I A) (ht : t ∉ D) : P t ↔ P (.inr z) := by
      rcases t with j | y
      · exact h.of_balls hr hb j z hz
      · exact (h.of_balls hr hb i y ht).symm.trans (h.of_balls hr hb i z hz)
    exact (same _ hv).trans (same _ hw).symm

/-- The surviving edges after deleting a finite set of balls and walls. -/
def Remaining (W q : ℝ) (x : I → A → ℝ) (D : Finset (Vertex I A))
    (v w : Vertex I A) : Prop :=
  v ∉ D ∧ w ∉ D ∧ Adj W q x v w

/-- A path between any two surviving vertices. Every edge of the path
avoids the deleted vertices at both ends. -/
theorem connected_after_deletion (hr : Rigid W q x) (hd : 2 ≤ Fintype.card A)
    (hD : D.card ≤ Fintype.card A) (hv : v ∉ D) (hw : w ∉ D) :
    ReflTransGen (Remaining W q x D) v w := by
  have h : Along W q x D (ReflTransGen (Remaining W q x D) v) := by
    intro y z hy hz he
    exact ⟨fun p => p.tail ⟨hy, hz, he⟩, fun p => p.tail ⟨hz, hy, adj_symm he⟩⟩
  exact (h.constant hr hd hD hv hw).mp .refl

theorem square_connected_after_deletion {x : I → Fin 2 → ℝ}
    {D : Finset (Vertex I (Fin 2))} {v w : Vertex I (Fin 2)} (hr : Rigid W q x)
    (hD : D.card ≤ 2) (hv : v ∉ D) (hw : w ∉ D) :
    ReflTransGen (Remaining W q x D) v w :=
  connected_after_deletion hr (by simp) (by simpa using hD) hv hw

end Jammed.WallGraph
