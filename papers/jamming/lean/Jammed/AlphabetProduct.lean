import Jammed.AlphabetGraft

/-! # The independent filling bound for actual point sets

A fixed family of site locations is compatible with a collection of
independently oriented scaffolds. For each total number of added disks
the coefficient counts all assignments, retaining the labeled sites.
At most a factor eight is lost in passing to square equivalence classes.
-/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset Jammed.Population Polynomial

/-- The hypotheses concern unfilled scaffolds. No assumptions on the
assignment map or on its stabilizers are required. -/
theorem product_bound {b h m n : ℕ} (K : (Fin b → Bool) → Finset Pt) (c : Fin h → Pt)
    (hi : Function.Injective K) (hs : ∀ t, Sites (K t) c) (hn : ∀ t, (K t).card = n)
    (hb : ∀ t, Boxed (m*W) (K t)) (hp : ∀ t, Pinned m (K t)) (k : ℕ) :
    ∃ R : Finset (Finset Pt),
      (∀ Y ∈ R, Y.card = n+k ∧ Separated Y ∧ Boxed (m*W) Y ∧ Pinned m Y ∧
        ∃ t : Fin b → Bool, ∃ a : Slots.Word Gaps.weight h k, graft (K t) c a.val = Y) ∧
      (∀ Y ∈ R, ∀ Z ∈ R, Equivalent (m*W) Y Z → Y = Z) ∧
      2^b * (((1 + 40*X^4 + 93*X^5 + 38*X^6 + 2*X^7 : ℕ[X])^h).coeff k) ≤
        8 * R.card := by
  let build (x : (Fin b → Bool) × Slots.Word Gaps.weight h k) : Finset Pt :=
    graft (K x.1) c x.2.val
  have he : Function.Injective build := by
    intro x y hxy
    obtain ⟨hK,hw⟩ := graft_unique (f := x.2.val) (g := y.2.val) (hs x.1) (hs y.1) hxy
    exact Prod.ext (hi hK) (Subtype.ext hw)
  obtain ⟨R,hr,hd,hc⟩ := Slots.independent (m*W) build he
  rw [Gaps.inventory_filling] at hc
  refine ⟨R,?_,hd,hc⟩
  intro Y hY
  obtain ⟨⟨t,a⟩,rfl⟩ := hr Y hY
  refine ⟨?_,(hs t).graft_sep _,(hs t).graft_box (hb t) _,(hs t).graft_pin (hp t) _,t,a,rfl⟩
  change (graft (K t) c a.val).card = n+k
  rw [(hs t).graft_card,hn]
  exact congrArg (n + ·) a.property.symm

end Jammed.Plane.Alphabet
