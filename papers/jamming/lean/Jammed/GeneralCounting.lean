import Jammed.GeneralCountingPad

/-! # Simultaneous bounds over all populations up to n

The same alphabet bounds the number of unordered fully jammed packings
over all populations from 1 to n, and the number of weak local maximum
radii over those populations. Weakly maximizing positions are not counted.
-/

noncomputable section
namespace Jammed.Counting
open Physical Filter Topology
open scoped Classical

/-- All positive-radius fully jammed unordered packings of sizes 1 through n. -/
def fullUpTo (A : Type*) [Fintype A] (n : ℕ) : Set (ℝ × Set (A → ℝ)) :=
  {z | 0 < z.1 ∧ ∃ (I : Type) (_ : Fintype I), Nonempty I ∧ Fintype.card I ≤ n ∧
    ∃ x : I → A → ℝ, Packing z.1 x ∧ StrictMaximum z.1 x ∧ Set.range x = z.2}

/-- All positive weak local maximum values for sizes 1 through n. -/
def weakRadii (A : Type*) [Fintype A] (n : ℕ) : Set ℝ :=
  {r | 0 < r ∧ ∃ (I : Type) (_ : Fintype I), Nonempty I ∧ Fintype.card I ≤ n ∧
    ∃ x : I → A → ℝ, Packing r x ∧ LocalMaximum r x}

variable (A : Type*) [Fintype A] [Nonempty A] (n : ℕ)

/-- All populations together still require only n letters. -/
theorem fullUpTo_bound :
    (fullUpTo A n).Finite ∧ (fullUpTo A n).ncard ≤ base (Fintype.card A) ^ n := by
  have hc : Fintype.card (Fin n → Letter A) = base (Fintype.card A) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin, letter_card]
  rw [← hc]
  let R := fun (z : ℝ × Set (A → ℝ)) (w : Fin n → Letter A) =>
    0 < z.1 ∧ ∃ (k : ℕ) (_ : k < n) (f : Fin (k+1) → Letter A), pad n f = w ∧
      ∃ (I : Type) (_ : Fintype I), Nonempty I ∧
        ∃ x : I → A → ℝ, Packing z.1 x ∧ StrictMaximum z.1 x ∧
          Set.range x = z.2 ∧ Represents z.1 x f
  apply bound_by_words _ R
  · rintro z ⟨hr, I, inst, hne, hi, x, hp, hj, hx⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := I)).ne'
    obtain ⟨f, hf⟩ := exists_word_of_card hk hr hp
    exact ⟨pad n f, hr, k, by omega, f, rfl, I, inst, hne, x, hp, hj, hx, hf⟩
  · rintro z z' w ⟨hr, k, hk, f, he, I, _, _, x, hp, hj, hx, hf⟩
      ⟨hs, l, hl, g, he', J, _, _, y, hq, hm, hy, hg⟩
    have h := he.trans he'.symm
    have hkl := pad_width hk hl hf.first_ne_blank hg.first_ne_blank h
    subst l
    have hfg := pad_inj hk h
    subst g
    obtain ⟨hz, hz'⟩ := hf.unique hg hr.le hs.le hp hq hj hm
    exact Prod.ext hz (hx.symm.trans (hz'.trans hy))

private theorem endpoint_strict {I : Type} [Nonempty I] {r : ℝ} {x : I → A → ℝ}
    (hp : Packing r x) (h : 1/2 ≤ r) : StrictMaximum r x := by
  refine Eventually.of_forall ?_
  intro y s hrs hs
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨i⟩ := ‹Nonempty I›
  constructor
  · funext j b
    linarith only [h, hrs, hp.walls j b, hs.walls j b]
  · linarith only [h, hrs, hs.walls i a]

/-- Across sizes up to n the weak and strict sets of radii coincide.
In particular the possible radius 1/2 needs no positive-width hypothesis. -/
theorem weakRadii_eq_image : weakRadii A n = Prod.fst '' fullUpTo A n := by
  ext r
  constructor
  · rintro ⟨hr, I, inst, hne, hi, x, hp, hm⟩
    rcases lt_or_ge r (1/2) with hw | hw
    · obtain ⟨S, hS, hj⟩ := (localMaximum_iff_subpacking hp hr.le hw).mp hm
      obtain ⟨i, his⟩ := hS
      have hcard : Fintype.card S ≤ n := by
        rw [Fintype.card_coe]
        exact (Finset.card_le_univ S).trans hi
      have hf : Packing r (fun j : S => x j) :=
        packing_iff.mpr ((packing_iff.mp hp).restrict S)
      exact ⟨(r, Set.range (fun j : S => x j)),
        ⟨hr, S, inferInstance, ⟨⟨i, his⟩⟩, hcard, _, hf, hj, rfl⟩, rfl⟩
    · exact ⟨(r, Set.range x),
        ⟨hr, I, inst, hne, hi, x, hp, endpoint_strict A hp hw, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨hr, I, inst, hne, hi, x, hp, hj, _⟩, rfl⟩
    exact ⟨hr, I, inst, hne, hi, x, hp, hj.localMaximum⟩

/-- Rattlers are allowed in this bound on local maximum values. -/
theorem weakRadii_bound :
    (weakRadii A n).Finite ∧ (weakRadii A n).ncard ≤ base (Fintype.card A) ^ n := by
  rw [weakRadii_eq_image]
  obtain ⟨hf, hc⟩ := fullUpTo_bound A n
  exact ⟨hf.image Prod.fst, (Set.ncard_image_le hf).trans hc⟩

end Jammed.Counting
