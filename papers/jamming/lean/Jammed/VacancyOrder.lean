import Jammed.VacancyAxis

/-! # Elimination using an integer linear functional

Both negative-coordinate neighbours precede the current vertex. For a
mixed-sign step, the negative coordinate must have the larger weight.
An independent vacancy set leaves enough earlier neighbours to finish.
-/

noncomputable section
namespace Jammed.Vacancy
open Finset

variable {d m : ℕ} {p : Point d} {i j : Fin d}
  {D : Finset (Point d)} {v : Velocity d}

def height (p : Point d) : ℤ := ∑ z, ((d : ℤ) - z.val) * p z

lemma height_step (p : Point d) (i j : Fin d) (a b : ℤ) :
    height (step p i j a b) =
      height p + ((d : ℤ)-i.val)*a + ((d : ℤ)-j.val)*b := by
  simp [height, step, mul_add, mul_ite, sum_add_distrib]

private def Earlier (m : ℕ) (D : Finset (Point d)) (v : Velocity d) (p : Point d) :=
  ∀ q ∈ full d m \ D, height q < height p → ∀ i, v q i = 0

private lemma negative_pair (B : Bars m D v) (hp : p ∈ full d m \ D)
    (h : Earlier m D v p) (hij : i ≠ j) (hi : 0 < p i) (hj : 0 < p j)
    (hn : step p i j (-1) (-1) ∉ D) : v p i + v p j = 0 := by
  have hf := (mem_sdiff.mp hp).1
  have hb := (mem_full.mp hf).1
  have hq : step p i j (-1) (-1) ∈ full d m \ D := by
    have h₁ := hb i
    have h₂ := hb j
    rw [mem_sdiff, step_mem hf hij neg_sign neg_sign]
    exact ⟨by omega, hn⟩
  have hz := h _ hq (by rw [height_step]; simp; omega)
  have he := B.edge p hp i j hij _ _ neg_sign neg_sign hq
  simp only [rate, proj, hz, Int.cast_neg, Int.cast_one] at he
  linarith only [he]

private lemma mixed_pair (B : Bars m D v) (hp : p ∈ full d m \ D)
    (h : Earlier m D v p) (hij : i < j) (hi : 0 < p i) (hj : p j < m)
    (hn : step p i j (-1) 1 ∉ D) : v p i - v p j = 0 := by
  have hf := (mem_sdiff.mp hp).1
  have hb := (mem_full.mp hf).1
  have hq : step p i j (-1) 1 ∈ full d m \ D := by
    have h₁ := hb i
    have h₂ := hb j
    rw [mem_sdiff, step_mem hf hij.ne neg_sign pos_sign]
    exact ⟨by omega, hn⟩
  have hz := h _ hq (by rw [height_step]; simp; omega)
  have he := B.edge p hp i j hij.ne _ _ neg_sign pos_sign hq
  simp only [rate, proj, hz, Int.cast_neg, Int.cast_one] at he
  linarith only [he]

private lemma boundary_zero (hd : 3 ≤ d) (C : Independent m D) (B : Bars m D v)
    (hp : p ∈ full d m \ D) (h : Earlier m D v p) (hw : ∃ z, p z = 0 ∨ p z = m) :
    ∀ i, v p i = 0 := by
  let z : Fin d := ⟨d-1, by omega⟩
  have hf := (mem_sdiff.mp hp).1
  have hb := (mem_full.mp hf).1
  by_cases ha : onAxis z p
  · intro i
    rcases eq_or_ne i z with rfl | hi
    · exact axis_zero hd C B hp ha
    exact B.wall p hf i (Or.inl (ha i hi))
  unfold onAxis at ha
  push_neg at ha
  obtain ⟨i, hiz, hi⟩ := ha
  have hil : i < z := by have : z.val = d-1 := rfl; omega
  have hip : 0 < p i := lt_of_le_of_ne (hb i).1 (Ne.symm hi)
  have hn := fun hj => negative_pair B hp h hiz hip hj
    (C.near_wall hw _ _ hiz neg_sign neg_sign)
  have hm := fun hj => mixed_pair B hp h hil hip hj
    (C.near_wall hw _ _ hiz neg_sign pos_sign)
  have hv : v p i = 0 := by
    have hz := hb z
    have hi' := hb i
    by_cases h₀ : p z = 0
    · linarith only [B.wall p hf z (Or.inl h₀), hm (by omega)]
    by_cases h₁ : p z = m
    · linarith only [B.wall p hf z (Or.inr h₁), hn (by omega)]
    linarith only [hn (by omega), hm (by omega)]
  intro j
  rcases eq_or_ne i j with rfl | hij
  · exact hv
  rcases (hb j).1.eq_or_lt with he | hj
  · exact B.wall p hf j (Or.inl he.symm)
  have hh := negative_pair B hp h hij hip hj (C.near_wall hw _ _ hij neg_sign neg_sign)
  linarith only [hv, hh]

private lemma independent_sides (C : Independent m D) {a b : ℤ} {k : Fin d}
    (hp : step p i j a b ∈ D) (hb : sign b) (hjk : j ≠ k) {c : ℤ} (hc : sign c) :
    step p i k a c ∉ D := by
  have hh := C.apart _ hp j k hjk _ _ hb.neg hc
  rwa [step_side] at hh

private lemma interior_zero (hd : 3 ≤ d) (C : Independent m D) (B : Bars m D v)
    (hp : p ∈ full d m \ D) (h : Earlier m D v p)
    (hw : ¬∃ z, p z = 0 ∨ p z = m) : ∀ j, v p j = 0 := by
  let i : Fin d := ⟨0, by omega⟩
  have hb (a : Fin d) : 0 < p a ∧ p a < m := by
    have he := (mem_full.mp (mem_sdiff.mp hp).1).1 a
    have hn := not_exists.mp hw a
    omega
  have hi (j : Fin d) (hj : j ≠ i) : i < j := by have : i.val = 0 := rfl; omega
  have hv : v p i = 0 := by
    obtain ⟨j,hji⟩ := another (by omega : 2 ≤ d) i
    obtain ⟨k,hki,hkj⟩ := third hd hji.symm
    have both (a : Fin d) (ha : a ≠ i) (hn : step p i a (-1) (-1) ∉ D)
        (hm : step p i a (-1) 1 ∉ D) : v p i = 0 := by
      linarith only [negative_pair B hp h ha.symm (hb i).1 (hb a).1 hn,
        mixed_pair B hp h (hi a ha) (hb i).1 (hb a).2 hm]
    by_cases hn : step p i j (-1) (-1) ∈ D
    · exact both k hki (independent_sides C hn neg_sign hkj.symm neg_sign)
        (independent_sides C hn neg_sign hkj.symm pos_sign)
    by_cases hm : step p i j (-1) 1 ∈ D
    · exact both k hki (independent_sides C hm pos_sign hkj.symm neg_sign)
        (independent_sides C hm pos_sign hkj.symm pos_sign)
    exact both j hji hn hm
  intro j
  rcases eq_or_ne j i with rfl | hji
  · exact hv
  by_cases hn : step p i j (-1) (-1) ∈ D
  · obtain ⟨k,hki,hkj⟩ := third hd hji.symm
    have hk := negative_pair B hp h hki.symm (hb i).1 (hb k).1
      (independent_sides C hn neg_sign hkj.symm neg_sign)
    rw [step_swap] at hn
    have hj := negative_pair B hp h hkj.symm (hb j).1 (hb k).1
      (independent_sides C hn neg_sign hki.symm neg_sign)
    linarith only [hv, hk, hj]
  linarith only [hv, negative_pair B hp h hji.symm (hb i).1 (hb j).1 hn]

/-- The bar equations and wall-normal equalities already pin the entire array. -/
theorem Bars.pin (hd : 3 ≤ d) (C : Independent m D) (B : Bars m D v) :
    ∀ p ∈ full d m \ D, ∀ i, v p i = 0 := by
  classical
  intro p hp i
  by_contra hne
  let S := (full d m \ D).filter fun q => ∃ j, v q j ≠ 0
  have hs : S.Nonempty := ⟨p, mem_filter.mpr ⟨hp, i, hne⟩⟩
  obtain ⟨q, hq, hmin⟩ := exists_min_image S height hs
  obtain ⟨hf, j, hj⟩ := mem_filter.mp hq
  have h : Earlier m D v q := by
    intro r hr lt k
    by_contra hk
    exact lt.not_ge (hmin r (mem_filter.mpr ⟨hr, k, hk⟩))
  apply hj
  by_cases hw : ∃ z, q z = 0 ∨ q z = m
  · exact boundary_zero hd C B hf h hw j
  exact interior_zero hd C B hf h hw j

end Jammed.Vacancy
