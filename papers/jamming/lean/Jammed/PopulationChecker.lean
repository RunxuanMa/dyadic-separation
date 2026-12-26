import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The checkerboard population

Rows and columns start at zero. The outer frame is retained in full.
Only the cells strictly inside that frame with even index sum are opened.
Counting starts with equal-parity ordered pairs on an untrimmed square.
-/

namespace Jammed.Population.Board
open Finset

/-- The number of opened cells. All subtractions here are natural. -/
def Q (m : ℕ) : ℕ := ((m - 2)^2 + 1) / 2

/-- The remaining cells each have two possible orientations. -/
def F (m : ℕ) : ℕ := m^2 - Q m

/-- Inner seam vertices and centers of opened cells. -/
def H (m : ℕ) : ℕ := (m-1)^2 + Q m

/-- The population before any optional cavities are filled. -/
def base (m : ℕ) : ℕ := 16*m^2 + 4*m + 7*F m

private theorem parity_count (k t : ℕ) (ht : t < 2) :
    ((range k).filter fun i => i%2 = t).card = (k + (1-t)) / 2 := by
  induction k with
  | zero =>
    rw [range_zero, filter_empty, card_empty]
    omega
  | succ k ih =>
    rw [range_add_one, filter_insert]
    split
    · have h : k ∉ (range k).filter (fun i => i%2 = t) := by simp
      rw [card_insert_of_notMem h, ih]
      omega
    · rw [ih]
      omega

private theorem parity_squares (k : ℕ) :
    ((k+1)/2)^2 + (k/2)^2 = (k^2 + 1)/2 := by
  have h : ∃ j : ℕ, k = 2*j ∨ k = 2*j + 1 := ⟨k/2, by omega⟩
  obtain ⟨j, rfl | rfl⟩ := h
  · rw [show (2*j+1)/2 = j by omega, show 2*j/2 = j by omega,
      show (2*j)^2 = 4*j^2 by ring]
    omega
  · rw [show (2*j+1+1)/2 = j+1 by omega, show (2*j+1)/2 = j by omega,
      show (2*j+1)^2 + 1 = 2*((j+1)^2+j^2) by ring]
    omega

/-- Equal parity means even-even or odd-odd. -/
theorem card_checker (k : ℕ) :
    ((range k ×ˢ range k).filter (fun p => (p.1+p.2)%2 = 0)).card = (k^2 + 1)/2 := by
  let e := (range k).filter fun i => i%2 = 0
  let o := (range k).filter fun i => i%2 = 1
  have he : e.card = (k+1)/2 := parity_count k 0 (by decide)
  have ho : o.card = k/2 := parity_count k 1 (by decide)
  have h : ((range k ×ˢ range k).filter (fun p => (p.1+p.2)%2 = 0)) =
      (e ×ˢ e) ∪ (o ×ˢ o) := by
    ext p
    simp only [e, o, mem_filter, mem_union, mem_product, mem_range]
    omega
  have hd : Disjoint (e ×ˢ e) (o ×ˢ o) := by
    rw [disjoint_left]
    intro p
    simp only [e, o, mem_filter, mem_product, mem_range]
    omega
  rw [h, card_union_of_disjoint hd, card_product, card_product, he, ho,
    ← sq, ← sq, parity_squares]

/-- The interior even cells, using natural indices. -/
theorem card_open_range (m : ℕ) :
    ((range m ×ˢ range m).filter (fun p => 0 < p.1 ∧ p.1+1 < m ∧
      0 < p.2 ∧ p.2+1 < m ∧ (p.1+p.2)%2 = 0)).card = Q m := by
  rw [Q, ← card_checker]
  refine card_bij' (fun p _ => (p.1-1,p.2-1)) (fun p _ => (p.1+1,p.2+1))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp ⊢
    omega
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp ⊢
    omega
  · intro p hp
    simp only [mem_filter] at hp
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · intro p _
    simp

/-- The interior even cells, using bounded indices. -/
def opened (m : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter (fun p => 0 < p.1.val ∧ p.1.val+1 < m ∧ 0 < p.2.val ∧
    p.2.val+1 < m ∧ (p.1.val+p.2.val)%2 = 0)

theorem card_opened (m : ℕ) : (opened m).card = Q m := by
  rw [← card_open_range]
  refine card_bij (fun p _ => (p.1.val,p.2.val)) ?_ ?_ ?_
  · intro p hp
    simp only [opened, mem_filter, mem_univ, true_and] at hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr p.1.isLt,
      mem_range.mpr p.2.isLt⟩, hp⟩
  · intro p _ q _ hpq
    exact Prod.ext (Fin.ext (congrArg Prod.fst hpq)) (Fin.ext (congrArg Prod.snd hpq))
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    exact ⟨(⟨p.1,hp.1.1⟩,⟨p.2,hp.1.2⟩), mem_filter.mpr ⟨mem_univ _,hp.2⟩, rfl⟩

theorem card_full (m : ℕ) : ((opened m)ᶜ).card = F m := by
  rw [card_compl, card_opened, F, Fintype.card_prod, Fintype.card_fin, sq]

theorem open_le (m : ℕ) : Q m ≤ m^2 := by
  have h := Nat.pow_le_pow_left (Nat.sub_le m 2) 2
  unfold Q
  omega

theorem full_add_open (m : ℕ) : F m + Q m = m^2 := Nat.sub_add_cancel (open_le m)

theorem total_capacity (m : ℕ) :
    base m + 7*H m = 23*m^2 + 4*m + 7*(m-1)^2 := by
  unfold base H
  have h := full_add_open m
  omega

theorem half_full {m : ℕ} (hm : 2 ≤ m) : m^2 ≤ 2*F m := by
  have h := Nat.pow_lt_pow_left (show m-2 < m by omega) (by decide : 2 ≠ 0)
  unfold F Q
  omega

theorem base_bound {m : ℕ} (hm : 2 ≤ m) :
    2*base m ≤ 39*m^2 + 36*m := by
  have h : m^2 + 4 = (m-2)^2 + 4*m := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_sub_cancel_left]
    ring
  unfold base F Q
  omega

end Jammed.Population.Board
