import Jammed.VacancyBasic
import Mathlib.Tactic.NormNum

/-! # Independent vacancies leave enough contacts for a half-integral point

The integer corners around each added point form a half-cube. For any
two axes there are three pairs of corners whose contact sums coincide.
In each of the two triples any two corners are adjacent. Independence
allows at most one vacancy in each triple, leaving an intact pair.
-/

noncomputable section
namespace Jammed.Vacancy.Eight
open Finset

variable {m b : ℕ} {z x y : Point 8} {D : Finset (Point 8)} {i j k l p : Fin 8} {a t : ℤ}

def Corner (z x : Point 8) : Prop := ∀ r, x r = z r ∨ x r = z r + 1

private lemma free_three (hij : i ≠ j) :
    ∃ k l p : Fin 8, k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ p ≠ i ∧ p ≠ j ∧
      k ≠ l ∧ k ≠ p ∧ l ≠ p := by
  obtain ⟨k,hki,hkj⟩ := third (by decide : 3 ≤ 8) hij
  have h : (insert k {i,j} : Finset _).card ≤ 3 :=
    (card_insert_le _ _).trans (Nat.succ_le_succ card_le_two)
  obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card
    (h.trans_lt (show 3 < (univ : Finset (Fin 8)).card by decide))
  obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card
    ((card_insert_le l (insert k {i,j})).trans_lt (by simp; omega : _ < (univ : Finset (Fin 8)).card))
  simp only [mem_insert, mem_singleton, not_or] at hl hp
  exact ⟨k,l,p,hki,hkj,hl.2.1,hl.2.2,hp.2.2.1,hp.2.2.2,Ne.symm hl.1,Ne.symm hp.2.1,Ne.symm hp.1⟩

private lemma keep_pair (C : Independent m D) (ha : sign a)
    (hkl : k ≠ l) (hkp : k ≠ p) (hlp : l ≠ p) (x y : Point 8) :
    (x ∉ D ∧ y ∉ D) ∨
    (step x k l a a ∉ D ∧ step y k l (-a) (-a) ∉ D) ∨
    (step x k p a a ∉ D ∧ step y k p (-a) (-a) ∉ D) := by
  have pair {w : Point 8} {u : ℤ} (hu : sign u) (h : step w k l u u ∈ D) :
      step w k p u u ∉ D := by
    rw [← step_side w k l p u u u]
    exact C.apart _ h l p hlp _ _ hu.neg hu
  by_cases hx : x ∈ D
  · by_cases h : step y k l (-a) (-a) ∈ D
    · exact Or.inr (Or.inr ⟨C.apart _ hx k p hkp a a ha ha, pair ha.neg h⟩)
    exact Or.inr (Or.inl ⟨C.apart _ hx k l hkl a a ha ha,h⟩)
  by_cases hy : y ∈ D
  · by_cases h : step x k l a a ∈ D
    · exact Or.inr (Or.inr ⟨pair ha h,C.apart _ hy k p hkp _ _ ha.neg ha.neg⟩)
    exact Or.inr (Or.inl ⟨h,C.apart _ hy k l hkl _ _ ha.neg ha.neg⟩)
  exact Or.inl ⟨hx,hy⟩

private lemma full_of_corner (hz : z ∈ full 8 b) (hb : b < m) (h : Corner z x)
    (he : (∑ r, x r) % 2 = 0) : x ∈ full 8 m := by
  refine mem_full.mpr ⟨fun r => ?_,he⟩
  have := (mem_full.mp hz).1 r
  have := h r
  omega

private lemma corner_shift (h : Corner z x) (hkl : k ≠ l)
    (hk : x k+a = z k ∨ x k+a = z k+1) (hl : x l+a = z l ∨ x l+a = z l+1) :
    Corner z (step x k l a a) := by
  intro r
  rcases eq_or_ne r k with rfl | hrk
  · rwa [step_left hkl]
  rcases eq_or_ne r l with rfl | hrl
  · rwa [step_right hkl]
  rw [step_else hrk hrl]
  exact h r

private lemma shifted_x (z u a : ℤ) (hu : u = 0 ∨ u = 1) (he : u+a = 1-u) :
    z+u+a = z ∨ z+u+a = z+1 := by omega

private lemma shifted_y (z u a : ℤ) (hu : u = 0 ∨ u = 1) (he : u+a = 1-u) :
    z+(1-u)+(-a) = z ∨ z+(1-u)+(-a) = z+1 := by omega

private lemma step_even {x : Point 8} (he : (∑ r, x r) % 2 = 0) (i j : Fin 8) (a : ℤ) :
    (∑ r, step x i j a a r) % 2 = 0 := by
  rw [step_sum]
  omega

private lemma all_even (hz : (∑ r, z r) % 2 = 0) (u : ℤ) :
    (∑ r, (z r + u)) % 2 = 0 := by
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  omega

/-- The two contact vectors sum to a signed pair of standard basis vectors. -/
theorem surviving (C : Independent m D) (hz : z ∈ full 8 b) (hb : b < m)
    (hij : i ≠ j) (ha : sign a) :
    ∃ x ∈ full 8 m \ D, ∃ y ∈ full 8 m \ D,
      Corner z x ∧ Corner z y ∧ ∀ r, x r + y r =
        2*z r + 1 - (if r = i then a else 0) - (if r = j then a else 0) := by
  let u : ℤ := (1-a)/2
  have hu : (u = 0 ∨ u = 1) ∧ u + a = 1-u := by
    unfold sign at ha
    unfold u
    omega
  let X : Point 8 := fun r => z r + u
  let Y := step (fun r => z r + (1-u)) i j (-a) (-a)
  have hX : Corner z X := by intro r; rcases hu.1 with h | h <;> simp [X,h]
  have hZ : Corner z (fun r => z r + (1-u)) := by
    intro r
    rcases hu.1 with h | h <;> simp [h]
  have hY : Corner z Y := corner_shift hZ hij
    (shifted_y _ _ _ hu.1 hu.2) (shifted_y _ _ _ hu.1 hu.2)
  have hpar := (mem_full.mp hz).2
  have heX : (∑ r, X r) % 2 = 0 := all_even hpar u
  have heY : (∑ r, Y r) % 2 = 0 :=
    step_even (x := fun r => z r + (1-u)) (all_even hpar _) i j (-a)
  have he (r) : X r + Y r = 2*z r + 1 -
      (if r = i then a else 0) - (if r = j then a else 0) := by
    simp only [X, Y, step]
    split_ifs <;> ring
  obtain ⟨k,l,p,hki,hkj,hli,hlj,hpi,hpj,hkl,hkp,hlp⟩ := free_three hij
  have alt (w : Fin 8) (hwi : w ≠ i) (hwj : w ≠ j) (hkw : k ≠ w)
      (hx : step X k w a a ∉ D) (hy : step Y k w (-a) (-a) ∉ D) :
      ∃ x ∈ full 8 m \ D, ∃ y ∈ full 8 m \ D,
        Corner z x ∧ Corner z y ∧ ∀ r, x r + y r =
          2*z r + 1 - (if r = i then a else 0) - (if r = j then a else 0) := by
    have hx' : Corner z (step X k w a a) := corner_shift hX hkw
      (shifted_x _ _ _ hu.1 hu.2) (shifted_x _ _ _ hu.1 hu.2)
    have hy' : Corner z (step Y k w (-a) (-a)) := corner_shift hY hkw
      (by simpa only [Y, step_else hki hkj] using shifted_y (z k) u a hu.1 hu.2)
      (by simpa only [Y, step_else hwi hwj] using shifted_y (z w) u a hu.1 hu.2)
    refine ⟨_,mem_sdiff.mpr ⟨full_of_corner hz hb hx' (step_even heX k w a),hx⟩,
      _,mem_sdiff.mpr ⟨full_of_corner hz hb hy' (step_even heY k w (-a)),hy⟩,
      hx',hy',fun r => ?_⟩
    rw [← he]
    unfold step
    split_ifs <;> ring
  rcases keep_pair C ha hkl hkp hlp X Y with h | h | h
  · exact ⟨X,mem_sdiff.mpr ⟨full_of_corner hz hb hX heX,h.1⟩,Y,
      mem_sdiff.mpr ⟨full_of_corner hz hb hY heY,h.2⟩,hX,hY,he⟩
  · exact alt l hli hlj hkl h.1 h.2
  exact alt p hpi hpj hkp h.1 h.2

end Jammed.Vacancy.Eight
