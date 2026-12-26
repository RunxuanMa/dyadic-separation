import Jammed.LayersCode
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A grid with parity-dependent shifts in a cube

We use working coordinates with diameter one. The side available to the
centres is `m + δ`. The final rescaling includes the two half-diameter
margins at the walls.
-/

noncomputable section
namespace Jammed.Layers
open Finset

variable {t s w m k : ℕ} {δ h : ℝ} {E : Fin s → Finset (Fin t)}

abbrev Axis (t s : ℕ) := Fin t ⊕ Fin s
abbrev Block (t m : ℕ) := Fin t → Fin (m + 1)
abbrev Site (t s m k : ℕ) := Block t m × Block s k

theorem card_site (t s m k : ℕ) :
    Fintype.card (Site t s m k) = (m + 1)^t * (k + 1)^s := by
  simp [Site, Block]

/-- Pitch and shift conditions, including the two independent separation bounds. -/
structure Shape (w m k : ℕ) (δ h : ℝ) : Prop where
  mpos : 1 ≤ m
  kpos : 1 ≤ k
  dpos : 0 < δ
  dlt : δ < 1 / 2
  pitch : 1 / 2 < h
  unit : (w : ℝ) * δ^2 + h^2 = 1
  fit : (m : ℝ) + δ = k * h

lemma Shape.hpos (H : Shape w m k δ h) : 0 < h := by linarith [H.pitch]

section Geometry

variable {A X : Type} [Fintype A]

/-- Squared Euclidean distance. -/
def sqDist (x y : A → ℝ) : ℝ := ∑ a, (x a - y a)^2

/-- Lower and upper centre walls and minimum diameter. -/
structure Packing (l u D : ℝ) (P : X → A → ℝ) : Prop where
  walls : ∀ p a, l ≤ P p a ∧ P p a ≤ u
  pairs : ∀ p q, p ≠ q → D^2 ≤ sqDist (P p) (P q)

/-- The linearized nonoverlap and fixed-wall conditions. -/
structure Motion (l u D : ℝ) (P v : X → A → ℝ) : Prop where
  lo : ∀ p a, P p a = l → 0 ≤ v p a
  hi : ∀ p a, P p a = u → v p a ≤ 0
  edge : ∀ p q, sqDist (P p) (P q) = D^2 →
    0 ≤ ∑ a, (P p a - P q a) * (v p a - v q a)

/-- Triviality of the complete velocity cone. -/
def Rigid (l u D : ℝ) (P : X → A → ℝ) : Prop :=
  ∀ v, Motion l u D P v → v = 0

end Geometry

/-- Parity differences of vertical indices. -/
def changed (J K : Block s k) : Finset (Fin s) :=
  univ.filter fun b => (J b).val % 2 ≠ (K b).val % 2

@[simp] theorem mem_changed (J K : Block s k) (b : Fin s) :
    b ∈ changed J K ↔ (J b).val % 2 ≠ (K b).val % 2 := by simp [changed]

/-- Number of toggles in a horizontal coordinate. -/
def phase (E : Fin s → Finset (Fin t)) (J : Block s k) (a : Fin t) : ℕ :=
  ∑ b, if a ∈ E b then (J b).val else 0

def off (E : Fin s → Finset (Fin t)) (δ : ℝ) (J : Block s k) (a : Fin t) : ℝ :=
  if phase E J a % 2 = 0 then 0 else δ

theorem switch_iff (E : Fin s → Finset (Fin t)) (J K : Block s k) (a : Fin t) :
    a ∈ swing E (changed J K) ↔ phase E J a % 2 ≠ phase E K a % 2 := by
  have hh : (phase E J a + phase E K a) % 2 = incidences E (changed J K) a % 2 := by
    unfold phase incidences changed
    rw [← sum_add_distrib, sum_nat_mod, sum_filter]
    congr 1
    apply sum_congr rfl
    intro b _
    split_ifs <;> omega
  rw [swing, mem_filter, and_iff_right (mem_univ _), ← hh]
  omega

lemma off_bounds (H : Shape w m k δ h) (E : Fin s → Finset (Fin t))
    (J : Block s k) (a : Fin t) : 0 ≤ off E δ J a ∧ off E δ J a ≤ δ := by
  unfold off
  split <;> simp [H.dpos.le]

lemma off_sq (E : Fin s → Finset (Fin t)) (δ : ℝ) (J K : Block s k) (a : Fin t) :
    (off E δ J a - off E δ K a)^2 =
      if a ∈ swing E (changed J K) then δ^2 else 0 := by
  simp only [switch_iff]
  unfold off
  split_ifs <;> first | omega | ring

/-- The unscaled centre array, vertical directions last. -/
def grid (E : Fin s → Finset (Fin t)) (δ h : ℝ) (p : Site t s m k) : Axis t s → ℝ
  | .inl a => ((p.1 a).val : ℝ) + off E δ p.2 a
  | .inr b => ((p.2 b).val : ℝ) * h

/-- Ends of a nearest-neighbour step along one axis. -/
def lower (J : Block s k) (b : Fin s) (j : Fin k) : Block s k :=
  Function.update J b j.castSucc

def upper (J : Block s k) (b : Fin s) (j : Fin k) : Block s k :=
  Function.update J b j.succ

theorem changed_edge (J : Block s k) (b : Fin s) (j : Fin k) :
    changed (upper J b j) (lower J b j) = {b} := by
  ext c
  by_cases hc : c = b
  · subst c
    simp [upper, lower]
    omega
  simp [upper, lower, hc]

theorem unit_step (J : Block s k) (b : Fin s) (j : Fin k) (c : Fin s) :
    (((upper J b j c).val : ℝ) - (lower J b j c).val) = if c = b then 1 else 0 := by
  by_cases hc : c = b
  · subst c
    simp [upper, lower]
  simp [upper, lower, hc]

end Jammed.Layers
