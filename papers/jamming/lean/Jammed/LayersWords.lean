import Jammed.LayersCode
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

/-! # Short words selecting the shifted horizontal coordinates

A direct packing argument over six symbols gives many words agreeing in
at most two thirds of their positions. The six constant words are retained
to ensure that all horizontal coordinates occur.
-/

namespace Jammed.Layers
open Finset

abbrev Word (k : ℕ) := Fin (3*k) → Fin 6

variable {k s : ℕ}

def hits (x y : Word k) : ℕ := (univ.filter (fun i => x i = y i)).card

private lemma hits_comm (x y : Word k) : hits x y = hits y x := by
  simp only [hits, eq_comm]

private lemma weight_sum (x : Word k) : ∑ y : Word k, 10^(hits x y) = (15:ℕ)^(3*k) := by
  let f (i : Fin (3*k)) (b : Fin 6) := if x i = b then (10:ℕ) else 1
  have hf (i : Fin (3*k)) : ∑ b, f i b = 15 := by
    have h (b : Fin 6) : f i b = (if x i = b then 9 else 0) + 1 := by
      simp only [f]
      split <;> decide
    simp [h, sum_add_distrib]
  have hprod (y : Word k) : (10:ℕ)^(hits x y) = ∏ i, f i (y i) := by
    rw [hits, ← prod_const, prod_filter]
  simp only [hprod, ← Fintype.prod_sum f, hf, prod_const, card_univ, Fintype.card_fin]

private def bad (x : Word k) := univ.filter (fun y => 2*k < hits x y)

private lemma bad_card (x : Word k) : (bad x).card ≤ 36^k := by
  have h : (bad x).card * 10^(2*k) ≤ (15:ℕ)^(3*k) := by
    rw [← weight_sum x]
    calc
      _ = ∑ _y ∈ bad x, 10^(2*k) := by simp
      _ ≤ ∑ y ∈ bad x, 10^(hits x y) := by
        apply sum_le_sum
        intro y hy
        exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hy).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (10:ℕ)^(2*k))
  apply h.trans
  rw [pow_mul, pow_mul, ← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

private lemma add_word (hk : 0 < k) (C : Finset (Word k)) (hc : C.card < 6^k) :
    ∃ y : Word k, y ∉ C ∧ ∀ x ∈ C, hits x y ≤ 2*k := by
  have hu : (C.biUnion bad).card < (univ : Finset (Word k)).card := by
    calc
      _ ≤ ∑ x ∈ C, (bad x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ C, 36^k := sum_le_sum (fun x _ => bad_card x)
      _ = C.card * 36^k := by simp
      _ < 6^k * 36^k := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      _ = _ := by
        rw [← mul_pow, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
        rfl
  obtain ⟨y,_,hy⟩ := exists_mem_notMem_of_card_lt_card hu
  have hh (x) (hx : x ∈ C) : hits x y ≤ 2*k :=
    le_of_not_gt fun h => hy (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  refine ⟨y, fun h => ?_, hh⟩
  have h' := hh y h
  simp [hits] at h'
  omega

private lemma word_set (hk : 0 < k) (hlo : 6 ≤ s) (hhi : s ≤ 6^k) :
    ∃ C : Finset (Word k), C.card = s ∧
      (∀ b : Fin 6, (fun _ => b) ∈ C) ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → hits x y ≤ 2*k := by
  induction s, hlo using Nat.le_induction with
  | base =>
    let f : Fin 6 → Word k := fun b _ => b
    have hi : Function.Injective f := fun a b h => congrFun h ⟨0, by omega⟩
    refine ⟨univ.image f, ?_, fun b => mem_image_of_mem f (mem_univ b), ?_⟩
    · rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    intro x hx y hy hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hy
    have h : a ≠ b := fun he => hne (congrArg f he)
    simp [hits, f, h]
  | succ s _ ih =>
    obtain ⟨C,hC,hu,hh⟩ := ih (by omega)
    obtain ⟨z,hz,he⟩ := add_word hk C (by omega)
    refine ⟨insert z C, by rw [card_insert_of_notMem hz,hC], fun b =>
      mem_insert_of_mem (hu b), ?_⟩
    intro x hx y hy hne
    rcases mem_insert.mp hx with rfl | hx'
    · rw [hits_comm]
      exact he _ (mem_of_mem_insert_of_ne hy hne.symm)
    rcases mem_insert.mp hy with rfl | hy'
    · exact he _ hx'
    exact hh x hx' y hy' hne

/-- At most two thirds of the positions agree for any two different words. -/
theorem words (hk : 0 < k) (hlo : 6 ≤ s) (hhi : s ≤ 6^k) :
    ∃ W : Fin s → Word k, (∀ b : Fin 6, ∃ j, W j = fun _ => b) ∧
      ∀ i j, i ≠ j → hits (W i) (W j) ≤ 2*k := by
  obtain ⟨C,hC,hu,hh⟩ := word_set hk hlo hhi
  let e := (Fintype.equivFinOfCardEq (show Fintype.card C = s by simpa using hC)).symm
  refine ⟨fun j => (e j).val, fun b => ⟨e.symm ⟨_,hu b⟩, by simp⟩,?_⟩
  exact fun i j hij => hh _ (e i).property _ (e j).property fun he =>
    hij (e.injective (Subtype.ext he))

end Jammed.Layers
