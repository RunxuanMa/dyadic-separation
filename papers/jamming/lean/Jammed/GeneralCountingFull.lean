import Jammed.GeneralCountingCode
import Mathlib.Data.Set.Card

/-! # An exponential bound on the number of fully jammed packings

The count retains both the positive radius and the unordered centre set.
The cube has named walls. Passing to any further quotient decreases the
count. No bound on the number of connected components is needed.
-/

noncomputable section
namespace Jammed.Counting
open Physical
open scoped Classical

/-- A dimension-dependent alphabet size. -/
def base (d : ℕ) : ℕ := 2 ^ (2*d + 2*(2*d + 3)^d)

theorem letter_card (A : Type*) [Fintype A] :
    Fintype.card (Letter A) = base (Fintype.card A) := by
  have hc : Fintype.card (Set.Icc (-(span A)) (span A)) = 2 * Fintype.card A + 3 := by
    rw [Fintype.card_Icc, Int.card_Icc]
    unfold span
    omega
  simp only [Letter, Label, Payload, Offset, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_prop, hc, base, ← pow_add]
  exact congrArg (fun t : ℕ => 2 ^ t) (by omega)

/-- A relation suffices for counting when each object has a word and each
word describes at most one object. No canonical encoding is required. -/
theorem bound_by_words {X M : Type*} [Fintype M] (S : Set X) (R : X → M → Prop)
    (encode : ∀ x ∈ S, ∃ w, R x w)
    (unique : ∀ x y w, R x w → R y w → x = y) :
    S.Finite ∧ S.ncard ≤ Fintype.card M := by
  choose f hf using (fun x : S => encode x x.property)
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    exact unique x y (f y) (he ▸ hf x) (hf y)
  letI : Fintype S := Fintype.ofInjective f hi
  have hc : S.ncard = Fintype.card S := Nat.card_eq_fintype_card
  exact ⟨Set.finite_coe_iff.mp (Finite.of_injective f hi),
    hc.le.trans (Fintype.card_le_of_injective f hi)⟩

/-- Unordered fully jammed packings at all positive radii. -/
def full (A : Type*) [Fintype A] (n : ℕ) : Set (ℝ × Set (A → ℝ)) :=
  {z | 0 < z.1 ∧ ∃ x : Fin n → A → ℝ,
    Packing z.1 x ∧ StrictMaximum z.1 x ∧ Set.range x = z.2}

theorem exists_word_of_card {A I : Type*} [Fintype A] [Nonempty A] [Fintype I] [Nonempty I]
    {n : ℕ} {r : ℝ} {x : I → A → ℝ} (hi : Fintype.card I = n)
    (hr : 0 < r) (hp : Packing r x) : ∃ f : Fin n → Letter A, Represents r x f := by
  subst n
  exact exists_word hr hp

variable (A : Type*) [Fintype A] [Nonempty A] {n : ℕ}

/-- In each positive dimension at most C^n unordered fully jammed packings
exist in the unit cube, including the one-ball packing. -/
theorem full_bound (hn : 0 < n) :
    (full A n).Finite ∧ (full A n).ncard ≤ base (Fintype.card A) ^ n := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : Fintype.card (Fin n → Letter A) = base (Fintype.card A) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, letter_card]
  rw [← hc]
  let R := fun (z : ℝ × Set (A → ℝ)) (f : Fin n → Letter A) =>
    0 < z.1 ∧ ∃ x : Fin n → A → ℝ, Packing z.1 x ∧ StrictMaximum z.1 x ∧
      Set.range x = z.2 ∧ Represents z.1 x f
  apply bound_by_words _ R
  · rintro z ⟨hr, x, hp, hj, hx⟩
    obtain ⟨f, hf⟩ := exists_word_of_card (Fintype.card_fin n) hr hp
    exact ⟨f, hr, x, hp, hj, hx, hf⟩
  · rintro z z' f ⟨hr, x, hp, hj, hx, hf⟩ ⟨hs, y, hq, hk, hy, hg⟩
    obtain ⟨he, he'⟩ := hf.unique hg hr.le hs.le hp hq hj hk
    exact Prod.ext he (hx.symm.trans (he'.trans hy))

/-- Applies to radius projection and to any map identifying further
symmetries, in particular the square's dihedral action in dimension two. -/
theorem full_image_bound {X : Type*} (hn : 0 < n) (π : ℝ × Set (A → ℝ) → X) :
    (π '' full A n).Finite ∧ (π '' full A n).ncard ≤ base (Fintype.card A) ^ n := by
  obtain ⟨hf, hc⟩ := full_bound A hn
  exact ⟨hf.image π, (Set.ncard_image_le hf).trans hc⟩

end Jammed.Counting
