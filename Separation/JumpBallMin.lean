import Separation.JumpPotentialBase

/-! # Minimizing the distance potential over the full plane -/
noncomputable section
namespace Separation.Square.Jump
open Geometry

/-- Coordinatewise projection to the square never increases distance
to a site in the square. -/
theorem project_inside (y : Plane) :
    ∃ z : Plane, Inside z ∧ ∀ p : Plane, Inside p → ‖z-p‖ ≤ ‖y-p‖ := by
  let z : Plane := WithLp.toLp 2 (fun a => min 1 (max 0 (y a)))
  have hz (a : Fin 2) : z a = min 1 (max 0 (y a)) := rfl
  refine ⟨z,fun a => ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩,?_⟩
  intro p hp
  have h (a : Fin 2) : (z a-p a)^2 ≤ (y a-p a)^2 := by
    rw [hz]
    rcases le_total (y a) 0 with hy|hy
    · rw [max_eq_left hy,min_eq_right zero_le_one]
      nlinarith [(hp a).1]
    rw [max_eq_right hy]
    rcases le_total (y a) 1 with hy'|hy'
    · rw [min_eq_right hy']
    rw [min_eq_left hy']
    nlinarith [(hp a).2]
  have hd : ‖z-p‖^2 ≤ ‖y-p‖^2 := by
    rw [norm_eq,norm_eq]
    exact add_le_add (h 0) (h 1)
  nlinarith [norm_nonneg (y-p)]

/-- A global minimizer exists inside the square, so variations on both
sides are available even if a minimizer belongs to the boundary. -/
theorem U_minimizer {n : ℕ} {x : Fin n → Plane} (hx : ∀ i, Inside (x i)) :
    ∃ z : Plane, Inside z ∧ ∀ y : Plane, U x z ≤ U x y := by
  have ne : (levelAt (V := Fin 1) N B 0).Nonempty :=
    ⟨0,by simp,fun _ => inside_iff.mp (by intro a;simp)⟩
  have hc : Continuous (fun f : Fin 1 → Plane => U x (f 0)) := by
    unfold U
    fun_prop
  obtain ⟨f,hf,hm⟩ := (square_compact (Fin 1)).exists_isMinOn ne hc.continuousOn
  refine ⟨f 0,inside_iff.mpr (hf.2 0),fun y => ?_⟩
  obtain ⟨z,hz,hd⟩ := project_inside y
  have hs : (fun _ : Fin 1 => z) ∈ levelAt N B 0 :=
    ⟨by simp,fun _ => inside_iff.mp hz⟩
  exact (hm hs).trans (Finset.sum_le_sum fun i _ => hd (x i) (hx i))

end Separation.Square.Jump
