import Separation.JumpCuts
import Mathlib.Combinatorics.Hall.Finite

/-! # Matching a nearly separated tuple into a largest strict packing

A maximum-cardinality packing (not just an inclusion-maximal packing)
is a universal set of representatives for strict tuples, at cost t per
represented site. The exceptional sites may be assigned anywhere.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Finset
open scoped Classical
variable {t : ℝ} {V : Type} [Fintype V]

def Pack (t : ℝ) (P : Finset Plane) : Prop :=
  (∀ p ∈ P, Inside p) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → t < ‖p-q‖

theorem largest (ht : 0 < t) :
    ∃ P : Finset Plane, Pack t P ∧ ∀ Q, Pack t Q → Q.card ≤ P.card := by
  let sizes := {k : ℕ | ∃ P : Finset Plane, Pack t P ∧ P.card = k}
  have he : sizes.Nonempty := ⟨0,∅,by simp [Pack]⟩
  have hb : BddAbove sizes := by
    refine ⟨(⌊2/t⌋₊+1)^2,?_⟩
    rintro _ ⟨P,hP,rfl⟩
    simpa using capacity (x := fun i : P => i.val) ht
      (fun i => hP.1 _ i.property) (fun i j hij =>
        (hP.2 _ i.property _ j.property (fun h => hij (Subtype.ext h))).le)
  obtain ⟨P,hP,hc⟩ := Nat.sSup_mem he hb
  exact ⟨P,hP,fun Q hQ => hc.symm ▸ (le_csSup hb (show Q.card ∈ sizes from ⟨Q,hQ,rfl⟩))⟩

lemma fits {P : Finset Plane} (ht : 0 < t) (hm : ∀ Q, Pack t Q → Q.card ≤ P.card)
    (w : V → Plane) (hw : ∀ i, Inside (w i)) (hd : ∀ i j, i ≠ j → t < ‖w i-w j‖) :
    Fintype.card V ≤ P.card := by
  have hinj : Function.Injective w := by
    intro i j e
    by_contra h
    simpa [e,not_lt_of_ge ht.le] using hd i j h
  have hf : Pack t (univ.image w) := by
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact hw i
    intro p hp q hq hne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hq
    exact hd i j (fun h => hne (congrArg w h))
  simpa [card_image_of_injective _ hinj] using hm _ hf

theorem representatives {P : Finset Plane} (ht : 0 < t) (hp : Pack t P)
    (hm : ∀ Q, Pack t Q → Q.card ≤ P.card) (hn : Fintype.card V ≤ P.card)
    (D : Finset V) (y : V → Plane) (hy : ∀ i, i ∉ D → Inside (y i))
    (hsep : ∀ i, i ∉ D → ∀ j, j ∉ D → i ≠ j → t < ‖y i-y j‖) :
    ∃ f : V → Plane, Function.Injective f ∧
      ∀ i, f i ∈ P ∧ (i ∉ D → ‖y i-f i‖ ≤ t) := by
  let R (i : V) := P.filter (fun p => i ∉ D → ‖y i-p‖ ≤ t)
  suffices h : ∀ A : Finset V, A.card ≤ (A.biUnion R).card by
    obtain ⟨f,hf,hr⟩ := (all_card_le_biUnion_card_iff_existsInjective' R).mp h
    exact ⟨f,hf,fun i => mem_filter.mp (hr i)⟩
  intro A
  by_cases hd : ∃ i ∈ A, i ∈ D
  · obtain ⟨i,hi,hi'⟩ := hd
    refine (card_le_univ A).trans (hn.trans (card_le_card ?_))
    intro p h
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨h,fun hi'' => (hi'' hi').elim⟩⟩
  push_neg at hd
  let C := A.biUnion R
  let L := P \ C
  let U := A.image y
  have sub : C ⊆ P := by
    intro p h
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact (mem_filter.mp hi).1
  have cross (p) (hu : p ∈ U) (q) (hl : q ∈ L) : t < ‖p-q‖ := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
    have hq := mem_sdiff.mp hl
    by_contra! h
    exact hq.2 (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hq.1,fun _ => h⟩⟩)
  have dis : Disjoint U L := by
    apply disjoint_left.mpr
    intro p hu hl
    simpa [not_lt_of_ge ht.le] using cross p hu p hl
  have cu : U.card = A.card := by
    apply card_image_iff.mpr
    intro i hi j hj he
    by_contra hn'
    have hh := hsep i (hd i hi) j (hd j hj) hn'
    rw [he,sub_self,norm_zero] at hh
    exact ht.not_gt hh
  have hu : Pack t (U ∪ L) := by
    constructor
    · intro p h
      rcases mem_union.mp h with hu|hl
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
        exact hy _ (hd i hi)
      exact hp.1 p (mem_sdiff.mp hl).1
    intro p h q g hne
    rcases mem_union.mp h with a|b <;> rcases mem_union.mp g with c|d
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp a
      obtain ⟨j,hj,rfl⟩ := mem_image.mp c
      exact hsep i (hd _ hi) j (hd _ hj) (fun e => hne (congrArg y e))
    · exact cross _ a _ d
    · rw [norm_sub_rev]; exact cross _ c _ b
    exact hp.2 _ (mem_sdiff.mp b).1 _ (mem_sdiff.mp d).1 hne
  have hf := hm _ hu
  rw [card_union_of_disjoint dis,cu] at hf
  have he : L.card + C.card = P.card := card_sdiff_add_card_eq_card sub
  change A.card ≤ C.card
  omega

end Separation.Square.Jump
