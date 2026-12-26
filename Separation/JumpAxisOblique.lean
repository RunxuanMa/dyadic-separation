import Separation.JumpAxisExchange
import Separation.JumpAxisTurn

/-! # Every maximizer at a downward change has an oblique contact for large n

A spanning chain supplies a low-potential site near a midline. Repacking
a corner on a triangular lattice absorbs it while improving the objective.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Cube JumpCorner Finset
open scoped Classical
variable {n k : ℕ} {t : ℝ} {x : Fin n → Plane}

lemma Straight.near_midline (h : Straight x t k) (ht : 0 < t) :
    ∃ i a, |x i a - 1/2| ≤ t/2 := by
  obtain ⟨hk,a,b,h⟩ := h
  obtain ⟨i,hi,_⟩ := h (k/2) (by omega)
  have hl : 2*(((k/2:ℕ):ℝ)) ≤ k := by exact_mod_cast (by omega : 2*(k/2) ≤ k)
  have hu : (k:ℝ) ≤ 2*((k/2:ℕ):ℝ)+1 := by exact_mod_cast (by omega : k ≤ 2*(k/2)+1)
  refine ⟨i,a,abs_le.mpr ?_⟩
  constructor <;> linarith only [hi,hk,mul_le_mul_of_nonneg_right hl ht.le,
    mul_le_mul_of_nonneg_right hu ht.le,ht]

lemma corner_advantage (hn : 2 ≤ n) (hx : ∀ i, Inside (x i)) {i : Fin n} {a : Fin 2}
    (hm : |x i a - 1/2| ≤ 1/100) :
    ∃ p, Corner p ∧ U x (x i) + (n:ℝ)/100 ≤ U x p := by
  by_contra! h
  have he (q : Plane) : U x q = pay x i q + ‖q-x i‖ := by
    unfold U pay
    exact (sum_erase_add _ _ (mem_univ i)).symm
  have hp (p : Plane) (h' : Corner p) : pay x i p ≤ pay x i (x i)+(n:ℝ)/100 := by
    have hh := h p h'
    rw [he,he,sub_self,norm_zero,add_zero] at hh
    linarith only [hh,norm_nonneg (p-x i)]
  have hb := midline_bound x hx i a hp
  have h₁ : (n:ℝ) ≥ 2 := by exact_mod_cast hn
  have hc : ((univ.erase i).card:ℝ) = n-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.cast_sub (by omega),
      Nat.cast_one]
  linarith only [hb,hc,h₁,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) (univ.erase i).card)]

theorem break_oblique (hn : 10^22 ≤ n) (ht : t ∈ breaks n)
    (hx : Old (allPairs (Fin n)) N B t x) :
    ∃ i j, edge x (t^2) i j ∧ x i 0 ≠ x j 0 ∧ x i 1 ≠ x j 1 := by
  by_contra! h
  have ha : Axis x t := fun i j he => or_iff_not_imp_left.mpr (h i j he)
  have hp := pos_of_break ht
  obtain ⟨k,_,_,_,hc⟩ := axis_break ht hx ha
  obtain ⟨f,hf,he⟩ := axis_grid ht hx ha hc.1
  have hs : (10:ℝ)^11 ≤ Real.sqrt n :=
    Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact_mod_cast hn)
  have hsmall : t ≤ 1/10^10 := by
    linarith only [mul_le_mul_of_nonneg_left hs hp.le,axis_spacing ht hx ha]
  obtain ⟨i,a,hi⟩ := hc.near_midline hp
  have hbox (i) := inside_iff.mpr (hx.1.2 i)
  obtain ⟨p,hp',hg⟩ := corner_advantage (two_of_break ht) hbox
    (hi.trans (by linarith))
  exact (AxisPatch.corner_count (by omega) hp hsmall hp' hx i hg).not_ge
    (AxisPatch.grid_count hp hp' hbox hf he)

end Separation.Square.Jump
