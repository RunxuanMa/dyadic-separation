import Jammed.ExpandedLineBase

/-! # Exact line counts in a half period
-/

noncomputable section
namespace Jammed.Plane.Expanded.Sheet
open Angular

namespace Line

variable {d : Sheet} {m p : ℕ} {i : ℤ} {a x : ℝ} {e : ℕ}

/-- The one-dimensional enumeration is a disjoint union over all strips
strictly between consecutive centre coordinates. -/
theorem blocks (h : d.Valid m p) (f : ℤ → Finset ℝ)
    (hf : ∀ i : ℤ, ∀ x ∈ f i, Inside d (1/2) i x) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ (∃ i, x ∈ f i) ∧ 0 ≤ x ∧ x ≤ d.c m) ∧
      S.card = ∑ i ∈ Finset.range m, (f i).card := by
  refine ⟨(Finset.range m).biUnion (fun i => f i), ?_, ?_⟩
  · intro x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i,hi,hx⟩
      have hi' := Finset.mem_range.mp hi
      obtain ⟨hl,hu⟩ := hf i x hx
      have hl' := (ordered h).monotone (show (0:ℤ) ≤ i by omega)
      have hu' := (ordered h).monotone (show (i:ℤ)+1 ≤ m by omega)
      exact ⟨⟨i,hx⟩, by linarith [h.orig], by linarith⟩
    · rintro ⟨⟨i,hx⟩,hl,hu⟩
      obtain ⟨lo,hi⟩ := hf i x hx
      have h0 : 0 ≤ i := by
        by_contra! hi'
        have hb := (ordered h).monotone (show i+1 ≤ 0 by omega)
        linarith [h.orig]
      have hm : i < m := by
        by_contra! hi'
        have hb := (ordered h).monotone hi'
        linarith
      exact ⟨i.toNat, Finset.mem_range.mpr (by omega), by rwa [Int.toNat_of_nonneg h0]⟩
  · apply Finset.card_biUnion
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    rcases indices h (hf i x hxi) (hf j x hxj) with h'|h'
    · exact hij (by exact_mod_cast h')
    · norm_num at h'

def rowSet (d : Sheet) (a : ℝ) (e : ℕ) (i : ℤ) : Finset ℝ :=
  (Finset.range (d.s i+e+1)).image (fun k : ℕ => d.c i + a + k)

theorem rowSet_mem : x ∈ rowSet d a e i ↔ Row d a e i x := by
  simp only [rowSet, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, Row]
  exact exists_congr fun k => and_congr_right fun _ => eq_comm

theorem rowSet_card (d : Sheet) (a : ℝ) (e : ℕ) (i : ℤ) :
    (rowSet d a e i).card = d.s i + e + 1 := by
  unfold rowSet
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro k l hkl
  exact_mod_cast add_left_cancel hkl

theorem track_segment (h : d.Valid m p) (hs : Strip a e) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ Track d a e x ∧ 0 ≤ x ∧ x ≤ d.c m) ∧
      S.card = p + m * (e+1) := by
  obtain ⟨S,hS,hc⟩ := blocks h (rowSet d a e)
    (fun _ _ hx => row_half h hs (rowSet_mem.mp hx))
  refine ⟨S, ?_, ?_⟩
  · intro x
    simp only [hS, rowSet_mem, Track]
  · simp only [hc, rowSet_card, add_assoc, Finset.sum_add_distrib, h.total,
      Finset.sum_const, Finset.card_range, smul_eq_mul, mul_add]

def endSet (d : Sheet) (i : ℤ) : Finset ℝ := {d.c i + 1/2, d.c (i+1) - 1/2}

theorem endSet_mem : x ∈ endSet d i ↔ Ends d i x := by
  simp only [endSet, Finset.mem_insert, Finset.mem_singleton, Ends]

theorem endSet_card (h : d.Valid m p) (i : ℤ) : (endSet d i).card = 2 := by
  have he : d.c i + 1/2 ≠ d.c (i+1) - 1/2 := by linarith [rise h i]
  rw [endSet, Finset.card_insert_of_notMem (mt Finset.mem_singleton.mp he),
      Finset.card_singleton]

theorem end_segment (h : d.Valid m p) :
    ∃ S : Finset ℝ, (∀ x, x ∈ S ↔ d.D x ∧ 0 ≤ x ∧ x ≤ d.c m) ∧
      S.card = m * 2 := by
  obtain ⟨S,hS,hc⟩ := blocks h (endSet d)
    (fun _ _ hx => ends_half h (endSet_mem.mp hx))
  refine ⟨S, ?_, ?_⟩
  · intro x
    simp only [hS, endSet_mem, ends_iff]
  · simp only [hc, endSet_card h, Finset.sum_const, Finset.card_range, smul_eq_mul]

end Line

end Jammed.Plane.Expanded.Sheet
