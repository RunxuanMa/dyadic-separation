import Jammed.AlphabetProduct
import Jammed.Strict

/-! # Physical images of independent fillings -/

noncomputable section
namespace Jammed.Plane.Alphabet
open Finset Jammed.Population Polynomial

/-- The construction retains the compulsory choices and all words of
weight k. The point sets have already been scaled into the unit square. -/
theorem physical_family {b h m n : ℕ} (K : (Fin b → Bool) → Finset Pt) (c : Fin h → Pt)
    (hi : Function.Injective K) (hs : ∀ t, Sites (K t) c)
    (hk : ∀ t, Sound m (K t) ∧ (K t).card = n) (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    ∃ f : ((Fin b → Bool) × Slots.Word Gaps.weight h k) → Finset Pt,
      Function.Injective f ∧ ∀ t, Jam (n+k) (R m) (f t) := by
  let build (x : (Fin b → Bool) × Slots.Word Gaps.weight h k) : Finset Pt :=
    physical m (graft (K x.1) c x.2.val)
  refine ⟨build,?_,?_⟩
  · intro x y hxy
    obtain ⟨hK,hw⟩ := graft_unique (f := x.2.val) (g := y.2.val)
      (hs x.1) (hs y.1) (physical_inj m hxy)
    exact Prod.ext (hi hK) (Subtype.ext hw)
  · rintro ⟨t,a⟩
    obtain ⟨⟨hb,_,hp⟩,hcard⟩ := hk t
    refine physical_jam hm (by omega) ⟨(hs t).graft_box hb _,(hs t).graft_sep _,
      (hs t).graft_pin hp _⟩ ?_
    change (graft (K t) c a.val).card = n+k
    rw [(hs t).graft_card,hcard]
    exact congrArg (n + ·) a.property.symm

def InventoryBound (m b h n k : ℕ) : Prop :=
  ∃ D : Finset (Finset Pt), (∀ Y ∈ D, Jam (n+k) (R m) Y) ∧
    (∀ Y ∈ D, ∀ Z ∈ D, Equivalent 1 Y Z → Y = Z) ∧
    2^b * (((1 + 40*X^4 + 93*X^5 + 38*X^6 + 2*X^7 : ℕ[X])^h).coeff k) ≤
      8 * D.card

theorem physical_bound {b h m n : ℕ} (K : (Fin b → Bool) → Finset Pt) (c : Fin h → Pt)
    (hi : Function.Injective K) (hs : ∀ t, Sites (K t) c)
    (hk : ∀ t, Sound m (K t) ∧ (K t).card = n) (hm : 0 < m) (hn : 0 < n) (k : ℕ) :
    InventoryBound m b h n k := by
  obtain ⟨f,hf,hj⟩ := physical_family K c hi hs hk hm hn k
  obtain ⟨D,hd,hsep,hcard⟩ := Slots.independent 1 f hf
  rw [Gaps.inventory_filling] at hcard
  refine ⟨D,?_,hsep,hcard⟩
  intro Y hY
  obtain ⟨t,rfl⟩ := hd _ hY
  exact hj t

end Jammed.Plane.Alphabet
