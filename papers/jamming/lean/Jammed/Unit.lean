import Jammed.Packing
import Jammed.GeneralPhysical
import Jammed.PopulationDensity
import Mathlib.Tactic.FieldSimp

/-! # Transport to physical disks in the unit square -/

noncomputable section
namespace Jammed.Plane
open Finset

def L := Real.sqrt 2 * H
def R (m : ℕ) := Population.radius L m
def factor (m : ℕ) := R m / Real.sqrt 2
def unit (m : ℕ) (p : Pt) : Pt := (factor m * p.1 + R m, factor m * p.2 + R m)
def physical (m : ℕ) (S : Finset Pt) := S.image (unit m)

theorem sqrt2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
theorem sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
theorem L_pos : 0 < L := mul_pos sqrt2_pos H_pos
theorem radius_pos (m : ℕ) : 0 < R m := Population.radius_pos L_pos m
theorem radius_lt {m : ℕ} (hm : 0 < m) : R m < 1/2 :=
  lt_of_lt_of_eq (Population.radius_strictAnti L_pos hm) (by norm_num [Population.radius])
theorem scale_pos (m : ℕ) : 0 < factor m := div_pos (radius_pos m) sqrt2_pos

theorem unit_width (m : ℕ) : factor m * (m * W) = 1 - 2 * R m := by
  have hu : W = 2 * Real.sqrt 2 * L := by
    unfold L H
    rw [W_eq]
    linear_combination -2*(2+r)*sqrt2
  have hs : 0 < (m:ℝ)*L + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) L_pos.le) one_pos
  have he := sqrt2_pos
  unfold factor R Population.radius
  rw [hu]
  field_simp
  ring

theorem unit_gap (m : ℕ) : (2*R m)^2 = factor m ^ 2 * 8 := by
  rw [factor,div_pow,sqrt2]
  ring

theorem unit_inj (m : ℕ) : Function.Injective (unit m) := by
  intro p q h
  simp only [unit,Prod.mk.injEq,add_left_inj] at h
  exact Prod.ext (mul_left_cancel₀ (scale_pos m).ne' h.1) (mul_left_cancel₀ (scale_pos m).ne' h.2)

@[simp] theorem physical_card (m : ℕ) (S : Finset Pt) : (physical m S).card = S.card :=
  card_image_of_injective _ (unit_inj m)

theorem physical_inj (m : ℕ) : Function.Injective (physical m) := by
  intro S T h
  ext p
  have he : unit m p ∈ physical m S ↔ unit m p ∈ physical m T := by rw [h]
  simpa [physical,mem_image,(unit_inj m).eq_iff] using he

/-- Physical configurations are indexed by their own points; the axes are false and true. -/
def tuple (S : Finset Pt) (p : S) (b : Bool) := if b then p.val.2 else p.val.1

theorem dist_tuple {S : Finset Pt} (p q : S) :
    DistSq (tuple S) p q = dist2 p.val q.val := by
  simp [DistSq,tuple,dist2,add_comm]

theorem rate_tuple {S : Finset Pt} (p q : S) (v : S → Bool → ℝ) (z : ℝ) :
    PairRate (Physical.center z (tuple S)) v p q =
      dot (p.val-q.val) ((v p false,v p true) - (v q false,v q true)) := by
  simp [PairRate,Physical.center,tuple,dot,add_comm]

theorem dist_unit (m : ℕ) (p q : Pt) :
    dist2 (unit m p) (unit m q) = factor m^2 * dist2 p q := by
  simp only [dist2,unit]
  ring

theorem unit_coord {x : ℝ} {m : ℕ} (h : 0 ≤ x ∧ x ≤ m * W) :
    R m ≤ factor m*x + R m ∧ factor m*x + R m ≤ 1 - R m := by
  have hp := scale_pos m
  constructor
  · exact le_add_of_nonneg_left (mul_nonneg hp.le h.1)
  · linarith only [mul_le_mul_of_nonneg_left h.2 hp.le,unit_width m]

theorem physical_feasible {m : ℕ} {S : Finset Pt} (h : Sound m S) :
    Physical.Packing (R m) (tuple (physical m S)) := by
  constructor
  · intro p b
    obtain ⟨x,hx,he⟩ := mem_image.mp p.property
    have hu := h.1 x hx
    cases b
    · change R m ≤ p.val.1 ∧ p.val.1 ≤ 1 - R m
      rw [← he]
      exact unit_coord hu.1
    · change R m ≤ p.val.2 ∧ p.val.2 ≤ 1 - R m
      rw [← he]
      exact unit_coord hu.2
  · intro p q hpq
    obtain ⟨x,hx,he⟩ := mem_image.mp p.property
    obtain ⟨y,hy,hf⟩ := mem_image.mp q.property
    have hn : x ≠ y := fun e => hpq (Subtype.ext
      (he.symm.trans ((congrArg (unit m) e).trans hf)))
    rw [dist_tuple,← he,← hf,dist_unit,unit_gap]
    exact mul_le_mul_of_nonneg_left (h.2.1 _ hx _ hy hn) (sq_nonneg _)

end Jammed.Plane
