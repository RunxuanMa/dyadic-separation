import Jammed.General
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card

/-! # Independent vacancies on the even-sum integer lattice

The lattice is restricted to the finite centre cube. The diameter in
these coordinates is the square root of two. The signs used below are
integers equal to one or minus one.
-/

noncomputable section
namespace Jammed.Vacancy
open Finset

abbrev Point (d : ℕ) := Fin d → ℤ
abbrev Velocity (d : ℕ) := Point d → Fin d → ℝ

variable {d m : ℕ} {p : Point d} {i j : Fin d} {a b : ℤ}

/-- All integer sites, including both ends of each coordinate interval. -/
def box (d m : ℕ) : Finset (Point d) :=
  univ.image fun f : Fin d → Fin (m+1) => fun i => ((f i).val : ℤ)

theorem mem_box : p ∈ box d m ↔ ∀ i, 0 ≤ p i ∧ p i ≤ m := by
  constructor
  · intro hp
    obtain ⟨f, _, rfl⟩ := mem_image.mp hp
    exact fun i => ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ (f i).isLt)⟩
  intro hp
  let f (i : Fin d) : Fin (m+1) := ⟨(p i).toNat, by have := hp i; omega⟩
  exact mem_image.mpr ⟨f, mem_univ _, funext fun i => Int.toNat_of_nonneg (hp i).1⟩

/-- The full even-sum array. -/
def full (d m : ℕ) : Finset (Point d) :=
  (box d m).filter fun p => (∑ i, p i) % 2 = 0

theorem mem_full :
    p ∈ full d m ↔ (∀ i, 0 ≤ p i ∧ p i ≤ m) ∧ (∑ i, p i) % 2 = 0 := by
  rw [full, mem_filter, mem_box]

def sign (a : ℤ) : Prop := a = 1 ∨ a = -1

lemma sign.neg (ha : sign a) : sign (-a) := by unfold sign at *; omega

lemma sign.bounds (ha : sign a) : -1 ≤ a ∧ a ≤ 1 := by unfold sign at *; omega

lemma pos_sign : sign 1 := Or.inl rfl

lemma neg_sign : sign (-1) := Or.inr rfl

/-- A signed two-coordinate step. -/
def step (p : Point d) (i j : Fin d) (a b : ℤ) : Point d :=
  fun z => p z + (if z = i then a else 0) + (if z = j then b else 0)

lemma step_left (hij : i ≠ j) (p : Point d) (a b : ℤ) :
    step p i j a b i = p i + a := by simp [step, hij]

lemma step_right (hij : i ≠ j) (p : Point d) (a b : ℤ) :
    step p i j a b j = p j + b := by simp [step, hij.symm]

lemma step_else {z : Fin d} (hzi : z ≠ i) (hzj : z ≠ j) (p : Point d) (a b : ℤ) :
    step p i j a b z = p z := by simp [step, hzi, hzj]

lemma step_return (p : Point d) (i j : Fin d) (a b : ℤ) :
    step (step p i j a b) i j (-a) (-b) = p := by
  funext z
  unfold step
  split_ifs <;> ring

lemma step_swap (p : Point d) (i j : Fin d) (a b : ℤ) :
    step p i j a b = step p j i b a := by
  funext z
  unfold step
  ring

/-- Two neighbours using a common signed axis are themselves neighbours. -/
lemma step_side (p : Point d) (i j k : Fin d) (a b c : ℤ) :
    step (step p i j a b) j k (-b) c = step p i k a c := by
  funext z
  unfold step
  split_ifs <;> ring

lemma step_sum (p : Point d) (i j : Fin d) (a b : ℤ) :
    ∑ z, step p i j a b z = (∑ z, p z) + a + b := by
  simp [step, sum_add_distrib]

lemma step_mem (hp : p ∈ full d m) (hij : i ≠ j) (ha : sign a) (hb : sign b) :
    step p i j a b ∈ full d m ↔
      (0 ≤ p i+a ∧ p i+a ≤ m) ∧ (0 ≤ p j+b ∧ p j+b ≤ m) := by
  rw [mem_full]
  constructor
  · rintro ⟨hh, _⟩
    exact ⟨by simpa [step_left hij] using hh i, by simpa [step_right hij] using hh j⟩
  rintro ⟨hl, hr⟩
  constructor
  · intro z
    rcases eq_or_ne z i with rfl | hzi
    · rwa [step_left hij]
    rcases eq_or_ne z j with rfl | hzj
    · rwa [step_right hij]
    rw [step_else hzi hzj]
    exact (mem_full.mp hp).1 z
  rw [step_sum]
  have he := (mem_full.mp hp).2
  unfold sign at ha hb
  omega

/-- The two deleted sites may be arbitrarily close subject to the single
prohibition of a contact. The two-unit wall margin keeps all boundary bars. -/
structure Independent (m : ℕ) (D : Finset (Point d)) : Prop where
  sub : D ⊆ full d m
  deep : ∀ p ∈ D, ∀ i, 2 ≤ p i ∧ p i + 2 ≤ m
  apart : ∀ p ∈ D, ∀ i j, i ≠ j → ∀ a b, sign a → sign b → step p i j a b ∉ D

variable {D : Finset (Point d)}

lemma Independent.shell (C : Independent m D) (hp : p ∈ D) (hij : i ≠ j)
    (ha : sign a) (hb : sign b) : step p i j a b ∈ full d m \ D := by
  rw [mem_sdiff, step_mem (C.sub hp) hij ha hb]
  have hi := C.deep p hp i
  have hj := C.deep p hp j
  have hu := ha.bounds
  have hv := hb.bounds
  exact ⟨by omega, C.apart p hp i j hij a b ha hb⟩

lemma Independent.near_wall (C : Independent m D)
    (hp : ∃ z, p z = 0 ∨ p z = m) (i j : Fin d) (hij : i ≠ j) (ha : sign a) (hb : sign b) :
    step p i j a b ∉ D := by
  obtain ⟨z,hz⟩ := hp
  intro hd
  have hh := C.deep _ hd z
  have hu := ha.bounds
  have hv := hb.bounds
  by_cases hzi : z = i
  · subst z; rw [step_left hij] at hh; omega
  by_cases hzj : z = j
  · subst z; rw [step_right hij] at hh; omega
  rw [step_else hzi hzj] at hh
  omega

/-- Projection on the signed edge direction. -/
def proj (v : Velocity d) (p : Point d) (i j : Fin d) (a b : ℤ) : ℝ :=
  a * v p i + b * v p j

def rate (v : Velocity d) (p : Point d) (i j : Fin d) (a b : ℤ) : ℝ :=
  proj v (step p i j a b) i j a b - proj v p i j a b

/-- Restrictions of a feasible velocity. Values of the extension at deleted
sites may be arbitrary since all such sites are interior. -/
structure Rows (m : ℕ) (D : Finset (Point d)) (v : Velocity d) : Prop where
  lo : ∀ p ∈ full d m, ∀ i, p i = 0 → 0 ≤ v p i
  hi : ∀ p ∈ full d m, ∀ i, p i = m → v p i ≤ 0
  edge : ∀ p ∈ full d m \ D, ∀ i j, i ≠ j → ∀ a b, sign a → sign b →
    step p i j a b ∈ full d m \ D → 0 ≤ rate v p i j a b

/-- The corresponding equalities. -/
structure Bars (m : ℕ) (D : Finset (Point d)) (v : Velocity d) : Prop where
  wall : ∀ p ∈ full d m, ∀ i, p i = 0 ∨ p i = m → v p i = 0
  edge : ∀ p ∈ full d m \ D, ∀ i j, i ≠ j → ∀ a b, sign a → sign b →
    step p i j a b ∈ full d m \ D → rate v p i j a b = 0

lemma third (hd : 3 ≤ d) (hij : i ≠ j) : ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
  have h : ({i, j} : Finset (Fin d)).card < (univ : Finset (Fin d)).card := by
    rw [card_pair hij, card_univ, Fintype.card_fin]
    exact hd
  obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card h
  simpa using (show ∃ k : Fin d, k ∉ ({i,j} : Finset (Fin d)) from ⟨k,hk⟩)

end Jammed.Vacancy
