import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

/-! # Removing the symmetries of the square

The underlying configurations are finite sets, so relabeling is already
factored out. A family of configurations need not itself be invariant
under the eight symmetries. Orbit removal works without this assumption.
-/

noncomputable section
namespace Jammed.Population
open Finset

/-- Exchange axes, then reflect the first and second output coordinates. -/
abbrev Sym := Bool × Bool × Bool

private def mirror (W : ℝ) (a : Bool) (x : ℝ) : ℝ := if a then W - x else x

def move (W : ℝ) (g : Sym) (p : ℝ × ℝ) : ℝ × ℝ :=
  (mirror W g.2.1 (if g.1 then p.2 else p.1), mirror W g.2.2 (if g.1 then p.1 else p.2))

def Equivalent (W : ℝ) (X Y : Finset (ℝ × ℝ)) : Prop :=
  ∃ g : Sym, X.image (move W g) = Y

private def compose (g h : Sym) : Sym :=
  (Bool.xor g.1 h.1, Bool.xor g.2.1 (if g.1 then h.2.2 else h.2.1),
    Bool.xor g.2.2 (if g.1 then h.2.1 else h.2.2))

private def inverse (g : Sym) : Sym :=
  if g.1 then (true, g.2.2, g.2.1) else g

private lemma mirror_mirror (W : ℝ) (a b : Bool) (x : ℝ) :
    mirror W a (mirror W b x) = mirror W (Bool.xor a b) x := by
  cases a <;> cases b <;> simp [mirror]

private lemma move_comp (W : ℝ) (g h : Sym) :
    move W g ∘ move W h = move W (compose g h) := by
  funext p
  rcases g with ⟨s, a, b⟩
  rcases h with ⟨t, c, d⟩
  cases s <;> cases t <;> simp [move, compose, mirror_mirror]

private lemma move_inv (W : ℝ) (g : Sym) :
    move W (inverse g) ∘ move W g = id := by
  funext p
  rcases g with ⟨s, a, b⟩
  cases s <;> cases a <;> cases b <;> simp [move, inverse, mirror]

theorem move_injective (W : ℝ) (g : Sym) : Function.Injective (move W g) :=
  Function.LeftInverse.injective
    (show Function.LeftInverse (move W (inverse g)) (move W g) from
      fun p => congrFun (move_inv W g) p)

/-- The eight coordinate formulas define an equivalence relation on finite
unlabeled configurations. -/
theorem equivalent_equivalence (W : ℝ) : Equivalence (Equivalent W) := by
  constructor
  · intro X
    exact ⟨(false, false, false), Finset.image_id'⟩
  · rintro X _ ⟨g, rfl⟩
    exact ⟨inverse g, by rw [image_image, move_inv, image_id]⟩
  · rintro X _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨compose h g, by rw [image_image, move_comp]⟩

/-- Retain one member of each class. The enumerating sets `orbit x` can
extend outside the finite input `E` and may have different sizes. -/
theorem extract {α : Type*} [DecidableEq α] {R : α → α → Prop}
    (hr : Equivalence R) (orbit : α → Finset α) {K : ℕ}
    (hmem : ∀ x y, R x y ↔ y ∈ orbit x) (hk : ∀ x, (orbit x).card ≤ K) (E : Finset α) :
    ∃ S : Finset α, S ⊆ E ∧ (∀ x ∈ S, ∀ y ∈ S, R x y → x = y) ∧
      (∀ x ∈ E, ∃ y ∈ S, R x y) ∧ E.card ≤ K * S.card := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨∅, by simp [h]⟩
    have hx' := (hmem x x).mp (hr.refl x)
    have hs : E \ orbit x ⊂ E :=
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 hx'⟩
    obtain ⟨S, hS, hu, hc, hcard⟩ := ih _ hs
    have hf (y) (hy : y ∈ S) : ¬R x y := fun h =>
      (mem_sdiff.mp (hS hy)).2 ((hmem _ _).mp h)
    have hxS : x ∉ S := fun h => hf x h (hr.refl x)
    refine ⟨insert x S, insert_subset hx (hS.trans sdiff_subset), ?_, ?_, ?_⟩
    · intro a ha b hb h
      rcases mem_insert.mp ha with rfl | ha'
      · rcases mem_insert.mp hb with rfl | hb'
        · rfl
        · exact (hf b hb' h).elim
      · rcases mem_insert.mp hb with rfl | hb'
        · exact (hf a ha' (hr.symm h)).elim
        · exact hu a ha' b hb' h
    · intro y hy
      by_cases h : y ∈ orbit x
      · exact ⟨x, mem_insert_self _ _, hr.symm ((hmem x y).mpr h)⟩
      · obtain ⟨z, hz, hyz⟩ := hc y (mem_sdiff.mpr ⟨hy, h⟩)
        exact ⟨z, mem_insert_of_mem hz, hyz⟩
    · rw [card_insert_of_notMem hxS, Nat.mul_succ, ← card_sdiff_add_card_inter E (orbit x)]
      exact Nat.add_le_add hcard ((card_le_card inter_subset_right).trans (hk x))

/-- A finite family of oriented packings contains a subset of pairwise
inequivalent representatives, losing a factor at most eight. -/
theorem square_representatives (W : ℝ) (E : Finset (Finset (ℝ × ℝ))) :
    ∃ S : Finset (Finset (ℝ × ℝ)), S ⊆ E ∧
      (∀ X ∈ S, ∀ Y ∈ S, Equivalent W X Y → X = Y) ∧
      (∀ X ∈ E, ∃ Y ∈ S, Equivalent W X Y) ∧ E.card ≤ 8 * S.card := by
  let orbit (X : Finset (ℝ × ℝ)) := (univ : Finset Sym).image (fun g => X.image (move W g))
  apply extract (equivalent_equivalence W) orbit _ _ E
  · intro X Y
    simp [Equivalent, orbit]
  · intro X
    exact card_image_le.trans (show (univ : Finset Sym).card ≤ 8 by
      simp [Sym, Fintype.card_prod])

/-- Each of `b` holes admits a Boolean choice, with the other holes fixed.
An injection into finite sets excludes duplicates under relabeling. -/
theorem representatives {b : ℕ} (W : ℝ) (f : (Fin b → Bool) → Finset (ℝ × ℝ))
    (hf : Function.Injective f) :
    ∃ S : Finset (Finset (ℝ × ℝ)), (∀ X ∈ S, ∃ t, f t = X) ∧
      (∀ X ∈ S, ∀ Y ∈ S, Equivalent W X Y → X = Y) ∧ 2^b ≤ 8 * S.card := by
  obtain ⟨S, hS, hu, _, h⟩ := square_representatives W (univ.image f)
  rw [card_image_of_injective _ hf, card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at h
  exact ⟨S, fun X hX => by simpa using hS hX, hu, h⟩

end Jammed.Population
