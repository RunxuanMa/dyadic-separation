import Jammed.AlphabetPacking

/-! # The hollow hexagon and the equivalence of the two tests

The outward inequalities and contact to the next tip make a scalar
quantity nonincreasing around each six-cycle. Equality propagates back
to the first tip. Thus all radial inequalities are tight.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset

private def flow (v : Velocity) (i : Index) : ℝ :=
  dot (tipAt i - tipAt (jump i)) (v (tipAt i))

private theorem one_step {S : Finset Pt} {v : Velocity} (hc : Contact (total S) v)
    {i : Index} (hi : tipAt i ∈ S) (hj : tipAt (jump i) ∈ S) :
    flow v (jump i) - dot (tipAt (jump i)) (v (tipAt (jump i))) ≤ flow v i := by
  have h := hc _ (mem_union_left _ hi) _ (mem_union_left _ hj) (jump_gap i)
  have he : tipAt (jump (jump i)) = tipAt (jump i) - tipAt i := by
    rw [← jump_sum i,add_sub_cancel_left]
  unfold flow
  rw [he]
  simp only [dot,Prod.fst_sub,Prod.snd_sub] at h ⊢
  linarith only [h]

/-- This includes the empty filling, for which the conclusion is vacuous. -/
theorem fixed_hollow {U : Finset Index} (h : Closed U) : Fixed (occupied false U) := by
  intro v hc hf
  have hstep (i) (hi : i ∈ U) := one_step hc (occupied_mem hi false) (occupied_mem (h i hi) false)
  have hmono (i) (hi : i ∈ U) : flow v (jump i) ≤ flow v i := by
    have hb := (radial hc hf (occupied_mem (h i hi) false)).1
    linarith only [hstep i hi,hb]
  intro p hp
  rcases mem_occupied.mp hp with ⟨he,_⟩ | ⟨i,hi,rfl⟩
  · contradiction
  have h₁ := h _ hi
  have h₂ := h _ h₁
  have h₃ := h _ h₂
  have h₄ := h _ h₃
  have h₅ := h _ h₄
  have hback := hstep _ h₅
  rw [jump_six] at hback
  apply (radial hc hf (occupied_mem hi false)).2
  linarith only [hback,hmono _ hi,hmono _ h₁,hmono _ h₂,hmono _ h₃,hmono _ h₄]

/-- In this specific fixed cavity, individual immobility already implies
collective immobility. The converse holds for arbitrary feasible fillings. -/
theorem fixed_iff_local {S : Finset Pt} (hs : Feasible S) : Fixed S ↔ Local S := by
  refine ⟨fixed_local hs,?_⟩
  intro hl
  rw [← reconstruct hs hl]
  by_cases h : 0 ∈ S
  · rw [show flag S = true from decide_eq_true h]
    exact fixed_hub (reach_selected hs hl h)
  · rw [show flag S = false from decide_eq_false h]
    exact fixed_hollow (closed_selected hs hl h)

end Jammed.Plane.Alphabet
