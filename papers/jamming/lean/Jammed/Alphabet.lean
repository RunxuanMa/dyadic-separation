import Jammed.AlphabetRing
import Jammed.AlphabetSix
import Jammed.AlphabetHull
import Jammed.AlphabetRay

/-! # All jammed fillings in the fixed regular dodecagon

A finite set of arbitrary real centers in the circumdisk passes the full
fixed-rim test exactly when it realizes one of the 174 letters. The same
statement holds for the one-particle test. The count retains orientations
relative to the numbered rim and forgets the labels of the added disks.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset Jammed.Population Polynomial

def realize (x : Gaps.Filling) : Finset Pt := occupied (Gaps.state x).1 (Gaps.state x).2

theorem realize_injective : Function.Injective realize := by
  intro x y h
  apply Gaps.state_injective
  have hx := decode (Gaps.state x).1 (Gaps.state x).2
  have hy := decode (Gaps.state y).1 (Gaps.state y).2
  exact Prod.ext (hx.1.symm.trans ((congrArg flag h).trans hy.1))
    (hx.2.symm.trans ((congrArg selected h).trans hy.2))

theorem realize_card (x : Gaps.Filling) : (realize x).card = Gaps.weight x := by
  rw [realize,occupied_card,Gaps.weight_state]

theorem centered {k : ℕ} (p : Gaps.Pattern k) :
    Feasible (occupied true (Gaps.tips p)) ∧ Fixed (occupied true (Gaps.tips p)) :=
  ⟨feasible_occupied (pattern_spaced p) _,fixed_hub (pattern_reach p)⟩

theorem hollow (p : Gaps.Pattern 5) :
    Feasible (occupied false (Gaps.tips p)) ∧ Fixed (occupied false (Gaps.tips p)) :=
  ⟨feasible_occupied (pattern_spaced p) _,fixed_hollow (pattern_closed p)⟩

/-- All letters give separated and collectively jammed point sets. -/
theorem sound (x : Gaps.Filling) : Feasible (realize x) ∧ Fixed (realize x) := by
  rcases x with (_|p|p|p|p|p)
  · exact ⟨feasible_occupied (U := ∅) (by simp [Spaced]) false,
      fixed_hollow (U := ∅) (by simp [Closed])⟩
  · exact centered p
  · exact centered p
  · exact centered p
  · exact hollow p
  · exact centered p

/-- Individual immobility suffices for exhaustion. -/
theorem exhaustive {S : Finset Pt} (hs : Feasible S) (hl : Local S) :
    ∃ x : Gaps.Filling, realize x = S := by
  have he := reconstruct hs hl
  have hsp := spaced_selected hs
  by_cases hz : 0 ∈ S
  · obtain ⟨k,p,hp⟩ := order_pattern hsp (reach_selected hs hl hz)
    rw [show flag S = true from decide_eq_true hz,← hp] at he
    have hb := Gaps.size_bounds p
    rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl
    · exact ⟨.inr (.inl p),he⟩
    · exact ⟨.inr (.inr (.inl p)),he⟩
    · exact ⟨.inr (.inr (.inr (.inl p))),he⟩
    · exact ⟨.inr (.inr (.inr (.inr (.inr p)))),he⟩
  · rw [show flag S = false from decide_eq_false hz] at he
    rcases (selected S).eq_empty_or_nonempty with h | h
    · rw [h] at he
      exact ⟨.inl (),he⟩
    · obtain ⟨p,hp⟩ := closed_pattern hsp (closed_selected hs hl hz) h
      rw [← hp] at he
      exact ⟨.inr (.inr (.inr (.inr (.inl p)))),he⟩

theorem classification (S : Finset Pt) :
    Feasible S ∧ Fixed S ↔ ∃! x : Gaps.Filling, realize x = S := by
  constructor
  · rintro ⟨hs,hf⟩
    obtain ⟨x,hx⟩ := exhaustive hs (fixed_local hs hf)
    exact ⟨x,hx,fun _ hy => realize_injective (hy.trans hx.symm)⟩
  · rintro ⟨x,rfl,_⟩
    exact sound x

theorem local_classification (S : Finset Pt) :
    Feasible S ∧ Local S ↔ ∃! x : Gaps.Filling, realize x = S := by
  rw [← classification]
  exact and_congr_right fun hs => (fixed_iff_local hs).symm

/-- A geometric formulation with the actual convex dodecagon and all
continuous motions of the added centers, keeping the rim fixed. -/
theorem path_classification (S : Finset Pt) :
    InPolygon S ∧ Still S ↔ ∃! x : Gaps.Filling, realize x = S := by
  rw [polygon_iff,← classification]
  exact and_congr_right fun hs => still_iff_fixed hs

theorem isolation_classification (S : Finset Pt) :
    InPolygon S ∧ Isolated S ↔ ∃! x : Gaps.Filling, realize x = S := by
  rw [polygon_iff,← classification]
  exact and_congr_right fun hs => isolated_iff_fixed hs

/-- Embed any one of the fillings in a larger packing. Additional contacts
are harmless. The only hypothesis on the exterior velocities is that the
twelve surrounding centers are stationary. -/
theorem lock_letter (x : Gaps.Filling) {S : Finset Pt} {v : Velocity} {c : Pt}
    (hc : Contact S v) (hr : Cage S v c)
    (hmem : ∀ p ∈ realize x, c+p ∈ S) : ∀ p ∈ realize x, v (c+p) = 0 := by
  have ht (p) (hp : p ∈ total (realize x)) : c+p ∈ S := by
    rcases mem_union.mp hp with h | h
    · exact hmem _ h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (hr _ i.isLt).1
  apply (sound x).2 (fun p => v (c+p)) _ (fun i => (hr _ i.isLt).2)
  intro p hp q hq hd
  have h := hc _ (ht _ hp) _ (ht _ hq) ((dist_translate _ _ _).trans hd)
  rw [add_sub_add_left_eq_sub] at h
  exact h

/-- The complete finite family, before any global square symmetry quotient. -/
def family : Finset (Finset Pt) := univ.image realize

theorem family_iff (S : Finset Pt) : S ∈ family ↔ Feasible S ∧ Fixed S := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact sound x
  · intro h
    obtain ⟨x,rfl,_⟩ := (classification S).mp h
    exact mem_image_of_mem _ (mem_univ _)

theorem family_card : family.card = 174 := by
  rw [family,card_image_of_injective _ realize_injective,card_univ]
  simp [Gaps.Filling,Fintype.card_sum,Gaps.card_three,Gaps.card_four,
    Gaps.card_five,Gaps.card_six]

/-- The generating polynomial counts actual geometric fillings. -/
theorem family_inventory :
    (∑ S ∈ family, (X : ℕ[X]) ^ S.card) = 1 + 40*X^4 + 93*X^5 + 38*X^6 + 2*X^7 := by
  rw [family,sum_image realize_injective.injOn]
  simp only [realize_card]
  exact Gaps.inventory_filling

end Jammed.Plane.Alphabet
