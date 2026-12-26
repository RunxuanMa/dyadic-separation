import Jammed.GeneralCountingExplore
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Int.Defs

/-! # Joining disconnected components in the auxiliary grid

We move only integer keys used for the encoding. No physical centres move.
If some keys cannot yet be reached, place their whole set just beyond a
coordinate extreme of the reached set. This keeps every actual contact local
and introduces a new grid step. Minimization finishes the construction.
-/

noncomputable section
namespace Jammed.Counting
open Finset
open scoped Classical

variable {I A B : Type*} {δ : B → A → ℤ} {k : I → A → ℤ} {o : I}
  {E : I → I → Prop}

def Covers (δ : B → A → ℤ) (k : I → A → ℤ) (E : I → I → Prop) : Prop :=
  ∀ i j, E i j → ∃ b, k i + δ b = k j

structure Layout (δ : B → A → ℤ) (k : I → A → ℤ) (o : I) (E : I → I → Prop) : Prop where
  inj : Function.Injective k
  start : k o = 0
  cover : Covers δ k E

theorem Covers.translate (hc : Covers δ k E) (hi : Function.Injective k) (o : I) :
    Layout δ (fun j => k j - k o) o E := by
  refine ⟨fun _ _ h => hi (sub_left_inj.mp h), sub_self _, ?_⟩
  intro i j hij
  obtain ⟨b, hb⟩ := hc i j hij
  refine ⟨b, ?_⟩
  dsimp only
  rw [← hb, sub_add_eq_add_sub]

variable [Fintype I]

def unseen (δ : B → A → ℤ) (k : I → A → ℤ) (o : I) : Finset I :=
  univ.filter fun j => ¬ Reached δ k o j

@[simp] theorem mem_unseen (i : I) : i ∈ unseen δ k o ↔ ¬ Reached δ k o i := by
  simp [unseen]

/-- Separate the reached and unreached keys strictly in one coordinate.
The two extreme keys then differ by the designated unit step. -/
theorem Layout.improve (h : Layout δ k o E) (hs : ∀ i j, E i j → E j i)
    (a : A) {b : B} (hb : δ b a = 1) (hn : (unseen δ k o).Nonempty) :
    ∃ l, Layout δ l o E ∧ (unseen δ l o).card < (unseen δ k o).card := by
  let S := univ.filter (Reached δ k o)
  have hS : S.Nonempty := ⟨o, mem_filter.mpr ⟨mem_univ _, reached_start δ k o⟩⟩
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun t => k t a) hS
  obtain ⟨j, hj, hmin⟩ := (unseen δ k o).exists_min_image (fun t => k t a) hn
  have hi' := (mem_filter.mp hi).2
  have hj' := (mem_unseen _).mp hj
  let c := k i + δ b - k j
  let l (t : I) := if Reached δ k o t then k t else k t + c
  have low (p : I) (hp : Reached δ k o p) : l p = k p := if_pos hp
  have high (p : I) (hp : ¬ Reached δ k o p) : l p = k p + c := if_neg hp
  have hgap (p q : I) (hp : Reached δ k o p) (hq : ¬ Reached δ k o q) :
      l p a < l q a := by
    have h₁ := hmax p (mem_filter.mpr ⟨mem_univ _, hp⟩)
    have h₂ := hmin q ((mem_unseen _).mpr hq)
    rw [low p hp, high q hq]
    simp only [c, Pi.add_apply, Pi.sub_apply, hb]
    omega
  have hmono (p : I) (hp : Reached δ k o p) : Reached δ l o p := by
    refine (hp (fun q => Reached δ k o q ∧ Reached δ l o q) ?_
      ⟨reached_start δ k o, reached_start δ l o⟩).2
    intro u v d he hu
    have hv := hu.1.step he
    refine ⟨hv, hu.2.step (b := d) ?_⟩
    rw [low u hu.1, low v hv, he]
  have hnew : Reached δ l o j := by
    apply (hmono i hi').step (b := b)
    rw [low i hi', high j hj']
    simp [c, add_comm]
  refine ⟨l, ⟨?_, (low o (reached_start δ k o)).trans h.start, ?_⟩, ?_⟩
  · intro p q he
    by_cases hp : Reached δ k o p
    · by_cases hq : Reached δ k o q
      · rw [low p hp, low q hq] at he
        exact h.inj he
      · exact False.elim ((hgap p q hp hq).ne (congrFun he a))
    · by_cases hq : Reached δ k o q
      · exact False.elim ((hgap q p hq hp).ne (congrFun he.symm a))
      · rw [high p hp, high q hq] at he
        exact h.inj (add_right_cancel he)
  · intro p q hpq
    obtain ⟨d, hd⟩ := h.cover p q hpq
    refine ⟨d, ?_⟩
    by_cases hp : Reached δ k o p
    · rw [low p hp, low q (hp.step hd), hd]
    · obtain ⟨d', hd'⟩ := h.cover q p (hs p q hpq)
      have hq : ¬ Reached δ k o q := fun hq => hp (hq.step hd')
      rw [high p hp, high q hq, add_right_comm, hd]
  · apply card_lt_card
    constructor
    · intro p hp
      exact (mem_unseen _).mpr (fun h => (mem_unseen _).mp hp (hmono p h))
    · exact fun hsub => (mem_unseen _).mp (hsub hj) hnew

/-- The contact graph may have any number of components. Their positions in
the encoding can be chosen so that all keys are reachable from zero. -/
theorem Covers.exists_accessible (hc : Covers δ k E) (hinj : Function.Injective k)
    (hs : ∀ i j, E i j → E j i) (a : A) {b : B} (hb : δ b a = 1) (o : I) :
    ∃ l, Accessible δ l o ∧ Covers δ l E := by
  let P (n : ℕ) := ∃ l, Layout δ l o E ∧ (unseen δ l o).card = n
  have he : ∃ n, P n := ⟨_, _, hc.translate hinj o, rfl⟩
  obtain ⟨l, hl, hn⟩ := Nat.find_spec he
  refine ⟨l, ⟨hl.inj, hl.start, ?_⟩, hl.cover⟩
  intro i
  by_contra hnot
  obtain ⟨w, hw, hlt⟩ := hl.improve hs a hb ⟨i, (mem_unseen _).mpr hnot⟩
  exact (hlt.trans_eq hn).not_ge (Nat.find_min' he ⟨w, hw, rfl⟩)

end Jammed.Counting
