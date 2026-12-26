import Jammed.AlphabetHex
import Jammed.AlphabetSpan

/-! # Extracting and realizing a set of tips

The center flag and the subset of tip indices are decoded directly from
a finite point set. Every locally blocked filling admits this description.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset

def flag (S : Finset Pt) : Bool := decide (0 ∈ S)
def selected (S : Finset Pt) : Finset Index := univ.filter (fun i => tipAt i ∈ S)
def occupied (w : Bool) (U : Finset Index) : Finset Pt :=
  if w then insert 0 (U.image tipAt) else U.image tipAt

@[simp] theorem mem_selected {i : Index} {S : Finset Pt} :
    i ∈ selected S ↔ tipAt i ∈ S := by simp [selected]

@[simp] theorem mem_occupied {p : Pt} {w : Bool} {U : Finset Index} :
    p ∈ occupied w U ↔ (w = true ∧ p = 0) ∨ ∃ i ∈ U, tipAt i = p := by
  cases w <;> simp [occupied]

theorem occupied_mem {U : Finset Index} {i : Index} (hi : i ∈ U) (w : Bool) :
    tipAt i ∈ occupied w U := mem_occupied.mpr (.inr ⟨i,hi,rfl⟩)

theorem decode (w : Bool) (U : Finset Index) :
    flag (occupied w U) = w ∧ selected (occupied w U) = U := by
  constructor
  · cases w <;> simp [flag,tip_ne]
  · ext i
    simp [tip_ne,tip_injective.eq_iff]

theorem occupied_card (w : Bool) (U : Finset Index) :
    (occupied w U).card = U.card + (if w then 1 else 0) := by
  have h : 0 ∉ U.image tipAt := by simp [tip_ne]
  cases w <;> simp [occupied,card_image_of_injective _ tip_injective,h]

theorem feasible_occupied {U : Finset Index} (h : Spaced U) (w : Bool) :
    Feasible (occupied w U) := by
  have ht : 8 ≤ T := by unfold T; linarith only [r_pos]
  constructor
  · intro p hp
    rcases mem_occupied.mp hp with ⟨_,rfl⟩ | ⟨i,_,rfl⟩
    · simpa [dot] using T_pos.le
    · rwa [tip_norm]
  · intro p hp i
    rcases mem_occupied.mp hp with ⟨_,rfl⟩ | ⟨j,_,rfl⟩
    · rw [dist_comm,dist_zero,rim_norm]
      exact ht
    · exact tip_rim j i
  · intro p hp q hq hn
    rcases mem_occupied.mp hp with ⟨_,rfl⟩ | ⟨i,hi,rfl⟩ <;>
      rcases mem_occupied.mp hq with ⟨_,rfl⟩ | ⟨j,hj,rfl⟩
    · exact (hn rfl).elim
    · rw [dist_comm,dist_zero,tip_norm]
    · rw [dist_zero,tip_norm]
    · exact (separated_iff i j).mpr (h _ hi _ hj (fun e => hn (congrArg tipAt e)))

theorem spaced_selected {S : Finset Pt} (hs : Feasible S) : Spaced (selected S) := by
  intro i hi j hj hn
  exact (separated_iff i j).mp (hs.sep _ (mem_selected.mp hi) _ (mem_selected.mp hj)
    (tip_injective.ne hn))

/-- The decoding theorem for arbitrary real input coordinates. -/
theorem reconstruct {S : Finset Pt} (hs : Feasible S) (hl : Local S) :
    occupied (flag S) (selected S) = S := by
  ext p
  rw [mem_occupied]
  constructor
  · rintro (⟨h,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact of_decide_eq_true h
    · exact mem_selected.mp hi
  · intro hp
    by_cases hn : p = 0
    · subst p
      exact .inl ⟨decide_eq_true hp,rfl⟩
    · obtain ⟨i,rfl⟩ := is_tip hs hl hp hn
      exact .inr ⟨i,mem_selected.mpr hp,rfl⟩

theorem reach_selected {S : Finset Pt} (hs : Feasible S) (hl : Local S)
    (hz : 0 ∈ S) : Reach (selected S) := by
  apply span_reach
  intro u hu
  apply hl _ hz
  · intro p hp hd
    have hn : p ≠ 0 := by rintro rfl; norm_num [dist2] at hd
    obtain ⟨i,rfl⟩ := is_tip hs hl hp hn
    have h := hu i (mem_selected.mpr hp)
    simp only [dot,Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero] at h ⊢
    linarith only [h]
  · intro i hi
    rw [dist_comm,dist_zero,rim_norm] at hi
    unfold T at hi
    linarith only [r_pos,hi]

theorem closed_selected {S : Finset Pt} (hs : Feasible S) (hl : Local S)
    (hz : 0 ∉ S) : Closed (selected S) := by
  intro i hi
  obtain ⟨p,hp,h⟩ := successor hs hl hz (mem_selected.mp hi)
  obtain ⟨j,rfl⟩ := is_tip hs hl hp (by rintro rfl; contradiction)
  rw [← positive_contact h.gap h.orient]
  exact mem_selected.mpr hp

/-- Sufficiency for all centered fillings with the gap condition. -/
theorem fixed_hub {U : Finset Index} (h : Reach U) : Fixed (occupied true U) := by
  intro v hc hf
  have hz : (0:Pt) ∈ occupied true U := mem_occupied.mpr (.inl ⟨rfl,rfl⟩)
  have hi (i : Index) (hi : i ∈ U) : dot (tipAt i) (v 0) ≤ dot (tipAt i) (v (tipAt i)) := by
    have he := hc _ (mem_union_left _ (occupied_mem hi true)) _ (mem_union_left _ hz)
      ((dist_zero _).trans (tip_norm i))
    rw [sub_zero] at he
    simp only [dot,Prod.fst_sub,Prod.snd_sub] at he ⊢
    linarith only [he]
  have h0 := reach_span h (v 0) (fun i hmem =>
    (hi i hmem).trans (radial hc hf (occupied_mem hmem true)).1)
  intro p hp
  rcases mem_occupied.mp hp with ⟨_,rfl⟩ | ⟨i,hmem,rfl⟩
  · exact h0
  · exact (radial hc hf (occupied_mem hmem true)).2 (by simpa [h0,dot] using hi i hmem)

end Jammed.Plane.Alphabet
