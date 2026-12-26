import Jammed.LayersBasic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

/-! # Separation and containment of the parity grid -/

noncomputable section
namespace Jammed.Layers
open Finset

variable {t s w m k : ℕ} {δ h : ℝ} {E : Fin s → Finset (Fin t)}

private lemma integer_gap {i j : ℕ} (hne : i ≠ j) : 1 ≤ |(i : ℝ) - j| := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hh : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    linarith [neg_le_abs ((i : ℝ) - j)]
  have hh : (j : ℝ) + 1 ≤ i := by exact_mod_cast hji
  linarith [le_abs_self ((i : ℝ) - j)]

private lemma even_gap {i j : ℕ} (hne : i ≠ j) (he : i % 2 = j % 2) :
    2 ≤ |(i : ℝ) - j| := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hh : (i : ℝ) + 2 ≤ j := by exact_mod_cast (by omega : i + 2 ≤ j)
    linarith [neg_le_abs ((i : ℝ) - j)]
  have hh : (j : ℝ) + 2 ≤ i := by exact_mod_cast (by omega : j + 2 ≤ i)
  linarith [le_abs_self ((i : ℝ) - j)]

private lemma horizontal_gap (H : Shape w m k δ h) (I I' : Block t m)
    (J K : Block s k) (a : Fin t) (ha : a ∈ swing E (changed J K)) :
    δ^2 ≤ (grid E δ h (I,J) (.inl a) - grid E δ h (I',K) (.inl a))^2 := by
  simp only [grid]
  rcases eq_or_ne (I a).val (I' a).val with he | hne
  · rw [he, add_sub_add_left_eq_sub, off_sq, if_pos ha]
  have hlo := off_bounds H E J a
  have hhi := off_bounds H E K a
  rw [sq_le_sq, abs_of_pos H.dpos]
  rcases lt_or_gt_of_ne hne with hi | hi
  · have hh : ((I a).val : ℝ) + 1 ≤ (I' a).val := by exact_mod_cast hi
    apply le_trans _ (neg_le_abs _)
    linarith [H.dlt]
  have hh : ((I' a).val : ℝ) + 1 ≤ (I a).val := by exact_mod_cast hi
  apply le_trans _ (le_abs_self _)
  linarith [H.dlt]

private lemma vertical_gap (J K : Block s k) (b : Fin s) (hb : b ∈ changed J K) :
    h^2 ≤ (((J b).val : ℝ)*h - (K b).val*h)^2 := by
  have hne : (J b).val ≠ (K b).val := fun he => (mem_changed J K b).mp hb (by rw [he])
  rw [← sub_mul, mul_pow, ← sq_abs ((↑(J b).val : ℝ) - _)]
  simpa only [one_pow, one_mul] using
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one (integer_gap hne) 2)
      (sq_nonneg h)

private lemma card_mul_le_squares {A : Type} [Fintype A] (S : Finset A)
    (f : A → ℝ) (c : ℝ) (hS : ∀ a ∈ S, c ≤ (f a)^2) :
    (S.card : ℝ) * c ≤ ∑ a, (f a)^2 := by
  calc
    _ = ∑ _a ∈ S, c := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ S, (f a)^2 := sum_le_sum hS
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => sq_nonneg _)

/-- The weighted parity condition translated to a lower bound for squared distances. -/
theorem weight_bound (C : Cover E w) (H : Shape w m k δ h)
    {S : Finset (Fin s)} (hS : S.Nonempty) :
    1 ≤ ((swing E S).card : ℝ)*δ^2 + (S.card : ℝ)*h^2 := by
  rcases C.distance S hS with hd | ⟨hw, hs⟩
  · have ht : (4 : ℝ)*w ≤ S.card*(w:ℝ) + 3*((swing E S).card : ℝ) := by exact_mod_cast hd
    have hs : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr hS
    have hdh : 0 ≤ 3*h^2 - w*δ^2 := by nlinarith only [H.pitch, H.unit]
    linarith only [H.unit, mul_le_mul_of_nonneg_right ht (sq_nonneg δ),
      mul_le_mul_of_nonneg_right hs hdh]
  have hw' : (w : ℝ) ≤ 2 := by exact_mod_cast hw
  have hs' : (2 : ℝ) ≤ S.card := by exact_mod_cast hs
  have hdd : δ^2 ≤ (1 / 2 : ℝ)^2 := pow_le_pow_left₀ H.dpos.le H.dlt.le 2
  have hx : 0 ≤ ((swing E S).card : ℝ)*δ^2 :=
    mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  linarith only [H.unit, hdd, hx, mul_le_mul_of_nonneg_right hw' (sq_nonneg δ),
    mul_le_mul_of_nonneg_right hs' (sq_nonneg h)]

private lemma changing_gap (C : Cover E w) (H : Shape w m k δ h)
    (I I' : Block t m) (J K : Block s k) (hc : (changed J K).Nonempty) :
    1 ≤ sqDist (grid E δ h (I,J)) (grid E δ h (I',K)) := by
  rw [sqDist, Fintype.sum_sum_type]
  apply (weight_bound C H hc).trans
  exact add_le_add (card_mul_le_squares _ _ _ (horizontal_gap H I I' J K))
    (card_mul_le_squares _ _ _ (vertical_gap J K))

private lemma pair_gap (C : Cover E w) (H : Shape w m k δ h)
    (p q : Site t s m k) (hpq : p ≠ q) :
    1 ≤ sqDist (grid E δ h p) (grid E δ h q) := by
  obtain ⟨I, J⟩ := p
  obtain ⟨I', K⟩ := q
  rcases eq_or_ne J K with rfl | hne
  · have hI : I ≠ I' := fun he => hpq (by rw [he])
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hI
    apply le_trans _ (single_le_sum (f := fun c =>
      (grid E δ h (I,J) c - grid E δ h (I',J) c)^2) (fun c _ => sq_nonneg _)
      (mem_univ (.inl a)))
    simp only [grid, add_sub_add_right_eq_sub]
    rw [← sq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one
      (integer_gap (fun he => ha (Fin.ext he))) 2
  by_cases hc : (changed J K).Nonempty
  · exact changing_gap C H I I' J K hc
  obtain ⟨b, hb⟩ := Function.ne_iff.mp hne
  have he : (J b).val % 2 = (K b).val % 2 :=
    by_contra fun h' => hc ⟨b, (mem_changed J K b).mpr h'⟩
  apply le_trans _ (single_le_sum (f := fun c =>
    (grid E δ h (I,J) c - grid E δ h (I',K) c)^2) (fun c _ => sq_nonneg _)
    (mem_univ (.inr b)))
  simp only [grid]
  rw [← sub_mul, mul_pow, ← sq_abs (((J b).val : ℝ) - _)]
  have hh : 1 ≤ (2 : ℝ)^2*h^2 := by
    nlinarith only [H.pitch]
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num)
    (even_gap (fun he' => hb (Fin.ext he')) he) 2) (sq_nonneg h)

/-- Every mask family satisfying `Cover` gives a nonoverlapping packing. -/
theorem grid_packing (C : Cover E w) (H : Shape w m k δ h) :
    Packing 0 (m + δ) 1 (grid (m := m) (k := k) E δ h) := by
  constructor
  · rintro p (a | b)
    · have hi : ((p.1 a).val : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (p.1 a).isLt
      obtain ⟨hl, hu⟩ := off_bounds H E p.2 a
      exact ⟨add_nonneg (Nat.cast_nonneg _) hl, add_le_add hi hu⟩
    have hj : ((p.2 b).val : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (p.2 b).isLt
    exact ⟨mul_nonneg (Nat.cast_nonneg _) H.hpos.le,
      (mul_le_mul_of_nonneg_right hj H.hpos.le).trans_eq H.fit.symm⟩
  intro p q hpq
  rw [one_pow]
  exact pair_gap C H p q hpq

end Jammed.Layers
