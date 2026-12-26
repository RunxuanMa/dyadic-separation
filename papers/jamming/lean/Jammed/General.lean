import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Equal balls in a fixed cube

The centres lie in [0,W] in each coordinate. The minimum squared distance
is q. Thus for unit diameter use q = 1 and add one unit to W to recover the
side of the physical cube. The graph records the names of the walls.
-/

noncomputable section
namespace Jammed
open Finset

variable {I A : Type*} [Fintype A]

/-- Squared Euclidean distance in a family indexed by I. -/
def DistSq (x : I → A → ℝ) (i j : I) : ℝ := ∑ a, (x i a - x j a)^2

/-- Half the first variation of the squared distance. -/
def PairRate (x v : I → A → ℝ) (i j : I) : ℝ :=
  ∑ a, (x i a - x j a) * (v i a - v j a)

/-- Box and separation constraints with no assumption of jamming. -/
structure Feasible (W q : ℝ) (x : I → A → ℝ) : Prop where
  box : ∀ i a, 0 ≤ x i a ∧ x i a ≤ W
  sep : ∀ i j, i ≠ j → q ≤ DistSq x i j

/-- Infinitesimal motions respect each named contact inequality. -/
structure Motion (W q : ℝ) (x v : I → A → ℝ) : Prop where
  lo : ∀ i a, x i a = 0 → 0 ≤ v i a
  hi : ∀ i a, x i a = W → v i a ≤ 0
  pair : ∀ i j, i ≠ j → DistSq x i j = q → 0 ≤ PairRate x v i j

/-- Triviality of the complete velocity cone, with all walls fixed. -/
def Rigid (W q : ℝ) (x : I → A → ℝ) : Prop :=
  ∀ v, Motion W q x v → ∀ i a, v i a = 0

/-- Every contact at x, including each named wall incidence, also occurs at y. -/
structure ActiveLE (W q : ℝ) (x : I → A → ℝ) (U p : ℝ) (y : I → A → ℝ) : Prop where
  lo : ∀ i a, x i a = 0 → y i a = 0
  hi : ∀ i a, x i a = W → y i a = U
  pair : ∀ i j, i ≠ j → DistSq x i j = q → DistSq y i j = p

variable {W U q p : ℝ} {x y v : I → A → ℝ}

lemma distSq_nonneg (x : I → A → ℝ) (i j : I) : 0 ≤ DistSq x i j :=
  sum_nonneg fun _ _ => sq_nonneg _

lemma distSq_swap (x : I → A → ℝ) (i j : I) : DistSq x i j = DistSq x j i := by
  unfold DistSq
  exact sum_congr rfl fun _ _ => by ring

lemma pairRate_swap (x v : I → A → ℝ) (i j : I) : PairRate x v i j = PairRate x v j i := by
  unfold PairRate
  exact sum_congr rfl fun _ _ => by ring

lemma Rigid.eq_zero (hr : Rigid W q x) (hv : Motion W q x v) : v = 0 :=
  funext fun i => funext fun a => hr _ hv i a

/-- The exact finite straight-step identity, including the quadratic gain. -/
theorem distSq_step (x v : I → A → ℝ) (t : ℝ) (i j : I) :
    DistSq (x + t • v) i j =
      DistSq x i j + t * (2 * PairRate x v i j + t * DistSq v i j) := by
  simp only [DistSq, PairRate, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Reversing the displacement gives the useful direction for graph comparison. -/
theorem pairRate_sub (x y : I → A → ℝ) (i j : I) :
    2 * PairRate x (x - y) i j = DistSq x i j - DistSq y i j + DistSq (x - y) i j := by
  simp only [DistSq, PairRate, Pi.sub_apply, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- A weakly larger box and a weakly smaller contact distance at y give an
admissible velocity at x whenever the contacts at x persist. -/
theorem ActiveLE.motion (h : ActiveLE W q x U p y) (hW : W ≤ U) (hq : p ≤ q) :
    Motion W q x (x - y) := by
  constructor
  · intro i a ha
    simp only [Pi.sub_apply, h.lo i a ha, ha, sub_zero, le_refl]
  · intro i a ha
    simp only [Pi.sub_apply, h.hi i a ha, ha, sub_nonpos, hW]
  · intro i j hij he
    have e := pairRate_sub x y i j
    rw [he, h.pair i j hij he] at e
    linarith only [e, hq, distSq_nonneg (x - y) i j]

/-- Graph containment suffices for position uniqueness in the ordered case. -/
theorem Rigid.eq_of_activeLE (hr : Rigid W q x) (h : ActiveLE W q x U p y)
    (hW : W ≤ U) (hq : p ≤ q) : x = y :=
  sub_eq_zero.mp (hr.eq_zero (h.motion hW hq))

/-- For fixed q, two rigid realisations of one labelled active graph coincide. -/
theorem rigid_unique_fixed_q (hx : Rigid W q x) (hy : Rigid U q y)
    (hxy : ActiveLE W q x U q y) (hyx : ActiveLE U q y W q x) : x = y := by
  rcases le_total W U with h | h
  · exact hx.eq_of_activeLE hxy h le_rfl
  · exact (hy.eq_of_activeLE hyx h le_rfl).symm

/-- For fixed W, two rigid realisations of one labelled active graph coincide. -/
theorem rigid_unique_fixed_W (hx : Rigid W q x) (hy : Rigid W p y)
    (hxy : ActiveLE W q x W p y) (hyx : ActiveLE W p y W q x) : x = y := by
  rcases le_total p q with h | h
  · exact hx.eq_of_activeLE hxy le_rfl h
  · exact (hy.eq_of_activeLE hyx le_rfl h).symm

end Jammed
