import Jammed.VacancyBasic

/-! # Exact populations in odd-side boxes -/

namespace Jammed.Vacancy
open Finset

variable {d m : ℕ} {p : Point d}

/-- Count the sites before imposing parity. -/
theorem card_box (d m : ℕ) : (box d m).card = (m+1)^d := by
  have hi : Function.Injective (fun f : Fin d → Fin (m+1) =>
      fun i => ((f i).val : ℤ)) := by
    intro x y h
    funext i
    exact Fin.ext (Int.ofNat_inj.mp (congrFun h i))
  rw [box, card_image_of_injective _ hi, card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

private def flip (m : ℕ) (i : Fin d) (p : Point d) : Point d :=
  fun j => p j + if j = i then (m : ℤ) - 2 * p i else 0

private lemma flip_twice (m : ℕ) (i : Fin d) (p : Point d) :
    flip m i (flip m i p) = p := by
  funext j
  by_cases h : j = i
  · subst j
    simp [flip]
    ring
  simp [flip, h]

private lemma flip_box (hp : p ∈ box d m) (i : Fin d) : flip m i p ∈ box d m := by
  rw [mem_box]
  intro j
  by_cases h : j = i
  · subst j
    have hi := mem_box.mp hp i
    simp [flip]
    omega
  simpa [flip, h] using mem_box.mp hp j

private lemma flip_full (hp : p ∈ box d m) (hm : m % 2 = 1) (i : Fin d) :
    flip m i p ∈ full d m ↔ p ∉ full d m := by
  have he : ∑ j, flip m i p j = (∑ j, p j) + ((m : ℤ) - 2 * p i) := by
    simp [flip, sum_add_distrib]
  simp only [full, mem_filter, flip_box hp i, hp, true_and, he]
  omega

/-- The parity character averages to zero when the side is odd. -/
theorem half_box (hd : 0 < d) (hm : m % 2 = 1) :
    2 * (full d m).card = (m+1)^d := by
  let i : Fin d := ⟨0,hd⟩
  have hsub : full d m ⊆ box d m := filter_subset _ _
  have he : (full d m).card = (box d m \ full d m).card := by
    apply card_nbij' (flip m i) (flip m i)
    · intro p hp
      have hb := hsub hp
      exact mem_sdiff.mpr ⟨flip_box hb i, fun h => (flip_full hb hm i).mp h hp⟩
    · intro p hp
      exact (flip_full (mem_sdiff.mp hp).1 hm i).mpr (mem_sdiff.mp hp).2
    · exact fun p _ => flip_twice m i p
    exact fun p _ => flip_twice m i p
  have hu := card_sdiff_add_card_eq_card hsub
  rw [card_box, ← he] at hu
  omega

/-- Leading coefficient parametrized by a half side. -/
def mass (d : ℕ) := 2^(d-1)

/-- Exact size of every full array used in the all-population construction. -/
theorem full_odd (hd : 0 < d) (u : ℕ) :
    (full d (2*u+1)).card = mass d * (u+1)^d := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [half_box hd (by omega), show 2*u+1+1 = 2*(u+1) by omega, mul_pow]
  rw [mass, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd]

def side (u : ℕ) := 2*u+3

lemma side_pos (u : ℕ) : 1 ≤ side u := by unfold side; omega

theorem card_full_side (hd : 0 < d) (u : ℕ) :
    (full d (side u)).card = mass d * (u+2)^d := by
  rw [show side u = 2*(u+1)+1 by unfold side; omega, full_odd hd]

lemma Independent.mono {D T : Finset (Point d)} (h : D ⊆ T)
    (C : Independent m T) : Independent m D :=
  ⟨h.trans C.sub, fun p hp => C.deep p (h hp), fun p hp i j hij a b ha hb hq =>
    C.apart p (h hp) i j hij a b ha hb (h hq)⟩

lemma empty_independent (d m : ℕ) : Independent m (∅ : Finset (Point d)) :=
  ⟨empty_subset _, fun _ h => by simp at h, fun _ h => by simp at h⟩

end Jammed.Vacancy
