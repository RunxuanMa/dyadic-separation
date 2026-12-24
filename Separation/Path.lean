import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Explicit realization of the path Gram matrix

Edge i in this module goes from vertex i to vertex i+1, so it is the
vector u_(i+1) of the paper. The d independent edges span a d-dimensional
subspace of an ambient Euclidean space with d+2 coordinates.
-/

noncomputable section
namespace Separation.Path

open scoped RealInnerProductSpace
open Finset

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d+2))

/-- An out-of-range index is sent to zero. -/
def basis (d i : ℕ) : Space d :=
  if hi : i < d+2 then EuclideanSpace.single ⟨i,hi⟩ 1 else 0

def factor : ℝ := Real.sqrt (1/2)

def pair (d i : ℕ) : Space d := factor • (basis d i + basis d (i+1))

def vertex (d i : ℕ) : Space d := pair d 0 - pair d i

def edge (d i : ℕ) : Space d := vertex d (i+1) - vertex d i

variable {d i j : ℕ}

theorem factor_sq : factor * factor = 1/2 := by
  rw [← sq, factor, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1/2)]

theorem edge_eq (d i : ℕ) : edge d i = pair d i - pair d (i+1) := by
  unfold edge vertex
  abel

theorem edge_basis (d i : ℕ) :
    edge d i = factor • (basis d i - basis d (i+2)) := by
  rw [edge_eq, pair, pair, ← smul_sub]
  congr 1
  abel

theorem vertex_sum (d i : ℕ) : vertex d i = ∑ k ∈ range i, edge d k := by
  induction i with
  | zero => simp [vertex]
  | succ i ih => rw [sum_range_succ, ← ih, edge]; abel

theorem basis_inner (hi : i < d+2) (hj : j < d+2) :
    ⟪basis d i, basis d j⟫ = if i = j then 1 else 0 := by
  rw [basis, basis, dif_pos hi, dif_pos hj, EuclideanSpace.inner_single_left,
    EuclideanSpace.single_apply]
  simp [Fin.ext_iff]

theorem pair_inner (hi : i ≤ d) (hj : j ≤ d) :
    ⟪pair d i, pair d j⟫ =
      if i = j then 1 else if i+1 = j ∨ j+1 = i then 1/2 else 0 := by
  rw [pair, pair, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, factor_sq,
    inner_add_left, inner_add_right, inner_add_right,
    basis_inner (by omega : i < d+2) (by omega : j < d+2),
    basis_inner (by omega : i < d+2) (by omega : j+1 < d+2),
    basis_inner (by omega : i+1 < d+2) (by omega : j < d+2),
    basis_inner (by omega : i+1 < d+2) (by omega : j+1 < d+2)]
  split_ifs <;> first | omega | norm_num

/-- The precise Gram entries. -/
theorem gram (hi : i < d) (hj : j < d) :
    ⟪edge d i, edge d j⟫ =
      if i = j then 1 else if i+2 = j ∨ j+2 = i then -(1/2) else 0 := by
  rw [edge_basis, edge_basis, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, factor_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    basis_inner (by omega : i < d+2) (by omega : j < d+2),
    basis_inner (by omega : i < d+2) (by omega : j+2 < d+2),
    basis_inner (by omega : i+2 < d+2) (by omega : j < d+2),
    basis_inner (by omega : i+2 < d+2) (by omega : j+2 < d+2)]
  split_ifs <;> first | omega | norm_num

/-- Every consecutive sum of at least two edges has squared length two. -/
theorem interval_norm (h : i < j) (hj : j ≤ d) :
    ‖vertex d j - vertex d i‖^2 = if i+1 = j then 1 else 2 := by
  rw [← real_inner_self_eq_norm_sq, vertex, vertex, sub_sub_sub_cancel_left,
    inner_sub_left, inner_sub_right, inner_sub_right,
    pair_inner (h.le.trans hj) (h.le.trans hj), pair_inner (h.le.trans hj) hj,
    pair_inner hj (h.le.trans hj), pair_inner hj hj]
  split_ifs <;> first | omega | norm_num

/-- The exact values of the supporting functional at every old site.
The minimum and maximum are each attained on a consecutive pair except
where the corresponding pair extends beyond the index set. -/
theorem face (hi : i < d) (hj : j ≤ d) :
    ⟪edge d i, vertex d j - vertex d i⟫ =
      if j = i ∨ j+1 = i then 0 else if j = i+1 ∨ j = i+2 then 1 else 1/2 := by
  rw [edge_eq, vertex, vertex, sub_sub_sub_cancel_left,
    inner_sub_left, inner_sub_right, inner_sub_right,
    pair_inner hi.le hi.le, pair_inner hi.le hj, pair_inner hi hi.le, pair_inner hi hj]
  split_ifs <;> first | omega | norm_num

/-- Each successive edge has a new pivot in the coordinates counted
from the left. -/
theorem pivot (hi : i < d) (hj : j < d) (hij : i ≤ j) :
    ⟪basis d i, edge d j⟫ = if i = j then factor else 0 := by
  rw [edge_basis, real_inner_smul_right, inner_sub_right,
    basis_inner (by omega : i < d+2) (by omega : j < d+2),
    basis_inner (by omega : i < d+2) (by omega : j+2 < d+2),
    if_neg (by omega : i ≠ j+2)]
  split <;> simp

theorem independent (d : ℕ) : LinearIndependent ℝ (fun i : Fin d => edge d i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro g eq k
  by_contra hk
  let A := univ.filter (fun i => g i ≠ 0)
  have hA : A.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩
  let i := A.min' hA
  have gi : g i ≠ 0 := (mem_filter.mp (A.min'_mem hA)).2
  have test : ⟪basis d i, ∑ j : Fin d, g j • edge d j⟫ = 0 := by
    rw [eq, inner_zero_right]
  rw [inner_sum, sum_eq_single_of_mem i (mem_univ i)] at test
  · rw [real_inner_smul_right, pivot i.isLt i.isLt le_rfl, if_pos rfl] at test
    have hf : factor ≠ 0 := by
      intro h
      have hsq := factor_sq
      rw [h] at hsq
      norm_num at hsq
    exact (mul_ne_zero gi hf) test
  · intro j _ hji
    by_cases gj : g j = 0
    · rw [gj, zero_smul, inner_zero_right]
    have hij : i ≤ j := A.min'_le j (mem_filter.mpr ⟨mem_univ _, gj⟩)
    have ne : (i : ℕ) ≠ j := fun h => hji (Fin.ext h.symm)
    rw [real_inner_smul_right, pivot i.isLt j.isLt hij, if_neg ne, mul_zero]

/-- Strict positivity of the quadratic form of the realized Gram matrix. -/
theorem positive (g : Fin d → ℝ) (hg : ∃ i, g i ≠ 0) :
    0 < ∑ i, ∑ j, g i * g j * ⟪edge d i, edge d j⟫ := by
  let z := ∑ i, g i • edge d i
  have hz : z ≠ 0 := by
    intro eq
    obtain ⟨i, hi⟩ := hg
    exact hi (Fintype.linearIndependent_iff.mp (independent d) g eq i)
  have pos : 0 < ⟪z,z⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  unfold z at pos
  rw [sum_inner] at pos
  simp_rw [inner_sum, real_inner_smul_right, real_inner_smul_left] at pos
  simpa only [← mul_assoc, mul_comm (g _) (g _)] using pos

end Separation.Path
