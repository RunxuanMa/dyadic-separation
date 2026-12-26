import Jammed.AngularRim

/-! # Unit vectors of the two hexagonal fillings

Tip k is inside rim edge k. A wheel selects exactly the six even or the
six odd tips. All arithmetic here uses r² = 3.
-/

noncomputable section
namespace Jammed.Plane.Angular

def tipPoint : ℕ → Pt
  | 0 => (r/2,1/2)
  | 1 => (1/2,r/2)
  | 2 => (0,1)
  | 3 => (-1/2,r/2)
  | 4 => (-r/2,1/2)
  | 5 => (-1,0)
  | 6 => (-r/2,-1/2)
  | 7 => (-1/2,-r/2)
  | 8 => (0,-1)
  | 9 => (1/2,-r/2)
  | 10 => (r/2,-1/2)
  | 11 => (1,0)
  | _ => 0

def later (k : ℕ) := next (next k)
def toHub (k : ℕ) := -tipPoint k
def near (k : ℕ) := toHub ((k+11)%12)
def far (k : ℕ) := toHub (next k)

theorem later_lt (k : ℕ) : later k < 12 := next_lt _
theorem later_parity (k : ℕ) : later k % 2 = k % 2 := by unfold later next; omega

theorem near_later (k : ℕ) : near (later k) = far k := by
  unfold near far
  congr 1
  unfold later next
  omega

variable {k : ℕ}

theorem hub_unit (hk : k < 12) : dot (toHub k) (toHub k) = 1 := by
  interval_cases k <;> norm_num [tipPoint, toHub, dot] <;> linear_combination r_sq / 4

theorem near_unit (k : ℕ) : dot (near k) (near k) = 1 :=
  hub_unit (Nat.mod_lt _ (by decide))

theorem far_unit (k : ℕ) : dot (far k) (far k) = 1 := hub_unit (next_lt _)

theorem near_eq (hk : k < 12) : tipPoint k - rimPoint k = near k := by
  interval_cases k <;> apply Prod.ext <;>
    norm_num [near, toHub, tipPoint, rimPoint, halfSide, corner, H] <;> ring

theorem far_eq (hk : k < 12) : tipPoint k - rimPoint (next k) = far k := by
  interval_cases k <;> apply Prod.ext <;>
    norm_num [far, next, toHub, tipPoint, rimPoint, halfSide, corner, H] <;> ring

theorem slant_eq (hk : k < 12) : near k - dir k = far k := by
  rw [← near_eq hk, ← rim_displacement hk, ← far_eq hk, sub_sub_sub_cancel_right]

theorem inner_eq (hk : k < 12) : tipPoint (later k) - tipPoint k = dir (next k) := by
  interval_cases k <;> apply Prod.ext <;>
    norm_num [later, next, tipPoint, dir] <;> ring

theorem spoke_eq (hk : k < 12) : toHub k - dir (next k) = toHub (later k) := by
  rw [← inner_eq hk, toHub, toHub, sub_sub_eq_add_sub, neg_add_cancel, zero_sub]

theorem outer_cross (hk : k < 12) : cross (dir k) (near k) ≠ 0 := by
  have he : cross (dir k) (near k) = r/2 := by
    interval_cases k <;> norm_num [dir, near, toHub, tipPoint, cross] <;> ring
  rw [he]
  exact (half_pos r_pos).ne'

theorem square_cross (hk : k < 12) : cross (dir (next k)) (far k) ≠ 0 := by
  have he : cross (dir (next k)) (far k) = 1 := by
    interval_cases k <;> norm_num [next, dir, far, toHub, tipPoint, cross] <;>
      linear_combination r_sq / 4
  rw [he]
  exact one_ne_zero

theorem inner_cross (hk : k < 12) : cross (dir (next k)) (toHub k) ≠ 0 := by
  have he : cross (dir (next k)) (toHub k) = r/2 := by
    interval_cases k <;> norm_num [next, dir, toHub, tipPoint, cross] <;> ring
  rw [he]
  exact (half_pos r_pos).ne'

end Jammed.Plane.Angular
