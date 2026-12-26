import Jammed.ExpandedGraftUnit
import Jammed.ExpandedGraftWord

/-! # The complete alphabet on the extended arrays

The only array input is the unfilled scaffold in unit-diameter coordinates.
Physical normalization, rigidity, all letter choices and the square orbit
bound are consequences of that input.
-/

noncomputable section
namespace Jammed.Plane.Refinement
open Finset Jammed.Population Polynomial

variable {m p : ℕ}

theorem Required.family (h : Required m p) (hm : 0 < m) (k : ℕ) :
    ∃ f : ((Fin (Board.F m) → Bool) × Slots.Word Gaps.weight (Board.H m) k) → Finset Pt,
      Function.Injective f ∧ ∀ t, Jam (Board.base m + E m p + k) (R' m p) (f t) := by
  obtain ⟨K,c,hi,hk⟩ := h
  let build (x : (Fin (Board.F m) → Bool) × Slots.Word Gaps.weight (Board.H m) k) :=
    normalize (R' m p) (Alphabet.graft (turn (K x.1)) (rotate ∘ c) x.2.val)
  have hs (u) := (hk u).2.2.turn_sites (hk u).2.1
  have ht := scale_at hm p
  refine ⟨build,?_,?_⟩
  · intro x y he
    have hh := normalize_inj ht.pos he
    obtain ⟨hK,hg⟩ := Alphabet.graft_unique (f := x.2.val) (g := y.2.val)
      (hs x.1) (hs y.1) hh
    exact Prod.ext (hi (turn_inj hK)) (Subtype.ext hg)
  · rintro ⟨t,a⟩
    have hh := (hk t).2.1.turn_sound.graft (hs t) a.val
    refine ht.jam hh (by unfold Board.base; positivity) ?_
    rw [(hs t).graft_card,turn_card,(hk t).1]
    exact congrArg ((Board.base m + E m p) + ·) a.property.symm

/-- Inequivalent unit-square packings for every specified excess population. -/
theorem Required.inventory (h : Required m p) (hm : 0 < m) (k : ℕ) :
    ∃ D : Finset (Finset Pt), (∀ Y ∈ D, Jam (Board.base m + E m p + k) (R' m p) Y) ∧
      (∀ Y ∈ D, ∀ Z ∈ D, Equivalent 1 Y Z → Y = Z) ∧
      2^(Board.F m) * (((1 + 40*X^4 + 93*X^5 + 38*X^6 + 2*X^7 : ℕ[X])^(Board.H m)).coeff k) ≤
        8 * D.card := by
  obtain ⟨f,hf,hj⟩ := h.family hm k
  obtain ⟨D,hd,hsep,hcard⟩ := Slots.independent 1 f hf
  rw [Gaps.inventory_filling] at hcard
  refine ⟨D,?_,hsep,hcard⟩
  intro Y hY
  obtain ⟨t,rfl⟩ := hd _ hY
  exact hj t

theorem Required.binary (h : Required m p) (hm : 0 < m) {a b : ℕ}
    (hab : a+b ≤ Board.H m) :
    ManyExpanded m p (Board.base m + E m p + 4*a + 7*b) (Board.F m + b) := by
  obtain ⟨f,hf,hj⟩ := h.family hm (4*a+7*b)
  obtain ⟨g,hg⟩ := binary_words hab (Board.F m)
  rw [add_assoc (Board.base m + E m p) (4*a) (7*b)]
  exact ⟨f ∘ g,hf.comp hg,fun t => hj (g t)⟩

theorem geometry (h : ∀ m p : ℕ, 3 ≤ m → p ≤ m → Required m p) : Geometry :=
  fun m p _ _ hm hp hab => (h m p hm hp).binary (by omega) hab

end Jammed.Plane.Refinement
