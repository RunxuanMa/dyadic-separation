import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact arithmetic for the two tilted square examples

Coordinates are stored as pairs of integers for a + b √3. A comparison
certificate uses two rational bounds on √3, and is deliberately one-sided.
All numerical instances use kernel reduction. No numerical oracle is imported.
-/
namespace Separation.Fourth
open scoped RealInnerProductSpace

abbrev Q := ℤ × ℤ
abbrev Point := Q × Q
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Face := Fin 2 × Bool

def plus (a b : Q) : Q := (a.1 + b.1, a.2 + b.2)
def minus (a b : Q) : Q := (a.1 - b.1, a.2 - b.2)
def times (a b : Q) : Q := (a.1*b.1 + 3*a.2*b.2, a.1*b.2 + a.2*b.1)
def pos (a : Q) : Bool :=
  decide (0 < 10000*a.1 + 17320*a.2) && decide (0 < 10000*a.1 + 17321*a.2)
def nn (a : Q) : Bool := (a == (0,0)) || pos a
def apart (a : Q) : Bool := pos a || pos (minus (0,0) a)
def diff (a b : Point) : Point := (minus a.1 b.1, minus a.2 b.2)
def dp (a b : Point) : Q := plus (times a.1 b.1) (times a.2 b.2)
def pairApart (a b : Point) : Bool := apart (minus a.1 b.1) || apart (minus a.2 b.2)
def axis (x : Point) (j : Fin 2) : Q := if j = 0 then x.1 else x.2
def gap (a b : Point) : Q := minus (dp (diff a b) (diff a b)) (8,0)
def wallGap (L : Q) (x : Point) (f : Face) : Q :=
  if f.2 then minus L (axis x f.1) else axis x f.1
def wallDir (u : Point) (f : Face) : Q :=
  if f.2 then minus (0,0) (axis u f.1) else axis u f.1

noncomputable section
def val (a : Q) : ℝ := a.1 + a.2 * Real.sqrt 3
def asPlane (a : Point) : Plane := WithLp.toLp 2 ![val a.1,val a.2]
def form (a : Point) (v : Plane) : ℝ := val a.1 * v 0 + val a.2 * v 1
def inward (f : Face) : Plane :=
  if f.2 then -EuclideanSpace.single f.1 (1:ℝ) else EuclideanSpace.single f.1 (1:ℝ)
def offset (f : Face) : ℝ := if f.2 then -1 else 0

@[simp] lemma val_zero : val (0,0) = 0 := by simp [val]
@[simp] lemma val_plus (a b : Q) : val (plus a b) = val a + val b := by
  simp only [val,plus,Int.cast_add]; ring
@[simp] lemma val_minus (a b : Q) : val (minus a b) = val a - val b := by
  simp only [val,minus,Int.cast_sub]; ring
@[simp] lemma val_times (a b : Q) : val (times a b) = val a * val b := by
  simp only [val,times,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [show ((a.1:ℝ) + a.2 * Real.sqrt 3) * (b.1 + b.2 * Real.sqrt 3) =
    a.1 * b.1 + (Real.sqrt 3)^2 * a.2 * b.2 +
      ((a.1:ℝ) * b.2 + a.2 * b.1) * Real.sqrt 3 by ring, h]

lemma pos_sound {a : Q} (h : pos a) : 0 < val a := by
  simp only [pos,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hl : (17320:ℝ) ≤ 10000*Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3]
  have hu : 10000*Real.sqrt 3 ≤ (17321:ℝ) := by
    nlinarith [Real.sqrt_nonneg 3]
  have h1 : (0:ℝ) < 10000*a.1 + 17320*a.2 := by exact_mod_cast h.1
  have h2 : (0:ℝ) < 10000*a.1 + 17321*a.2 := by exact_mod_cast h.2
  unfold val
  rcases le_total 0 (a.2:ℝ) with h'|h'
  · linarith [mul_le_mul_of_nonneg_right hl h']
  · linarith [mul_le_mul_of_nonpos_right hu h']

lemma nn_sound {a : Q} (h : nn a) : 0 ≤ val a := by
  simp only [nn,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|h
  · exact val_zero.ge
  exact (pos_sound h).le

lemma eq_zero_iff {a : Q} (h : nn a) : val a = 0 ↔ a = (0,0) := by
  simp only [nn,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|h
  · simp
  exact ⟨fun e => ((pos_sound h).ne' e).elim,fun e => e ▸ val_zero⟩

lemma apart_sound {a : Q} (h : apart a) : val a ≠ 0 := by
  simp only [apart,Bool.or_eq_true] at h
  rcases h with h|h
  · exact (pos_sound h).ne'
  have h' := pos_sound h
  rw [val_minus,val_zero] at h'
  linarith

@[simp] lemma asPlane_zero (a : Point) : asPlane a 0 = val a.1 := rfl
@[simp] lemma asPlane_one (a : Point) : asPlane a 1 = val a.2 := rfl

lemma pairApart_sound {a b : Point} (h : pairApart a b) : asPlane a ≠ asPlane b := by
  intro e
  simp only [pairApart,Bool.or_eq_true] at h
  rcases h with h|h
  · apply apart_sound h
    rw [val_minus,sub_eq_zero]
    exact congrArg (fun x : Plane => x 0) e
  apply apart_sound h
  rw [val_minus,sub_eq_zero]
  exact congrArg (fun x : Plane => x 1) e

lemma axis_eq (a : Point) (j : Fin 2) : val (axis a j) = asPlane a j := by
  fin_cases j <;> rfl

lemma inner_plane (a b : Plane) : ⟪a,b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply,Fin.sum_univ_two,mul_comm]

lemma inner_inward (f : Face) (x : Plane) :
    ⟪inward f, x⟫ = if f.2 then -x f.1 else x f.1 := by
  cases f with
  | mk j s =>
    cases s <;> simp [inward,EuclideanSpace.inner_single_left]

lemma val_wallDir (f : Face) (v : Point) : val (wallDir v f) = ⟪inward f,asPlane v⟫ := by
  rw [inner_inward,wallDir]
  split <;> simp [axis_eq]

lemma val_dp (a b : Point) : val (dp a b) = form a (asPlane b) := by
  simp [dp,form]

end
end Separation.Fourth
