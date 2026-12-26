import Jammed.VacancyCode
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Log

/-! # A large even parity code

Give the axes distinct binary labels. Each fibre of the parity map on
the even cube avoids pairs at Hamming distance two. A largest fibre has
at least the mean size, with no rank computation needed.
-/

namespace Jammed.Vacancy
open Finset

variable {d r : ℕ}

private abbrev Label (r : ℕ) := Fin r → Fin 2

private def bitSum (L : Fin d → Label r) (p : Point d) (a : Fin r) : ℤ :=
  ∑ i, p i * ((L i a).val : ℤ)

private def colour (L : Fin d → Label r) (p : Point d) : Label r :=
  fun a => ⟨(bitSum L p a % 2).toNat, by omega⟩

private lemma different_colour {p q : Point d} {L : Fin d → Label r} {i j : Fin d}
    {a : Fin r} (hp : p ∈ full d 1) (hq : q ∈ full d 1)
    (h₁ : L i a = 1) (h₀ : L j a = 0)
    (he : ∀ z, p z ≠ q z ↔ z = i ∨ z = j) : colour L p ≠ colour L q := by
  intro hc
  have hb : bitSum L p a - bitSum L q a = p i - q i := by
    unfold bitSum
    rw [← sum_sub_distrib, sum_eq_single i]
    · simp [h₁]
    · intro z _ hzi
      rcases eq_or_ne z j with rfl | hzj
      · simp [h₀]
      have hx : p z = q z := by_contra fun h => ((he z).mp h).elim hzi hzj
      rw [hx, sub_self]
    simp
  have hx := congrArg Fin.val (congrFun hc a)
  simp only [colour] at hx
  have h₁' := (mem_full.mp hp).1 i
  have h₂' := (mem_full.mp hq).1 i
  have hne := (he i).mpr (Or.inl rfl)
  omega

private lemma fibre_code {L : Fin d → Label r} (hL : Function.Injective L)
    (b : Label r) : Code ((full d 1).filter fun p => colour L p = b) := by
  refine ⟨filter_subset _ _, ?_⟩
  intro p hp q hq i j hij h
  obtain ⟨hp',he⟩ := mem_filter.mp hp
  obtain ⟨hq',hf⟩ := mem_filter.mp hq
  have hc := he.trans hf.symm
  obtain ⟨a,ha⟩ := Function.ne_iff.mp (hL.ne hij)
  rcases (by omega : L i a = 1 ∧ L j a = 0 ∨ L i a = 0 ∧ L j a = 1) with e | e
  · exact different_colour hp' hq' e.1 e.2 h hc
  exact different_colour hp' hq' e.2 e.1 (fun z => (h z).trans or_comm) hc

/-- With `r` binary label bits the retained parity-word set has relative
size at least `2^(-r)` within the even cube. -/
theorem code_exists (hd : 0 < d) (hr : d ≤ 2^r) :
    ∃ C : Finset (Point d), Code C ∧ C.Nonempty ∧ mass d ≤ 2^r * C.card := by
  have hcard : Fintype.card (Fin d) ≤ Fintype.card (Label r) := by
    simpa [Label] using hr
  obtain ⟨L⟩ := Function.Embedding.nonempty_of_card_le hcard
  let F (b : Label r) := (full d 1).filter fun p => colour L p = b
  obtain ⟨b, _, hb⟩ := exists_max_image univ (fun c => (F c).card) univ_nonempty
  have he : ∑ c, (F c).card = mass d := by
    unfold F
    rw [sum_card_fiberwise_eq_card_filter]
    simpa using full_odd hd 0
  have hs : mass d ≤ 2^r * (F b).card := by
    rw [← he]
    apply le_trans (sum_le_sum hb)
    simp [Label]
  refine ⟨F b, fibre_code L.injective b, ?_, hs⟩
  apply card_pos.mp
  by_contra! hz
  have h₀ : (F b).card = 0 := by omega
  rw [h₀, mul_zero] at hs
  exact (Nat.pow_pos (by decide : 0 < 2) (n := d-1)).not_ge hs

theorem logarithmic_code (hd : 0 < d) :
    ∃ C : Finset (Point d), Code C ∧ C.Nonempty ∧
      mass d ≤ 2^(Nat.clog 2 d) * C.card :=
  code_exists hd (Nat.le_pow_clog (by decide : 1 < 2) d)

end Jammed.Vacancy
