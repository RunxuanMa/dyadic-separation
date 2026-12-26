import Jammed.Tile

/-! # Separation certificate for the repeating array

The tests include all neighbouring translations. Even points from
different filling words have distinct addresses. Only two ring phases
of the same socket are allowed to conflict.
-/

namespace Jammed.Plane

def ringType (k : ℕ) : Option (Bool × Bool) :=
  if 20 ≤ k ∧ k < 26 then some (false,false)
  else if 40 ≤ k then some (false,true)
  else if 28 ≤ k ∧ k < 40 then some (true,decide (k%2 = 1))
  else none

def compatible (i j : ℕ) : Prop :=
  ∀ w a b : Bool, ringType i = some (w,a) → ringType j = some (w,b) → a = b

def ok (i j : ℕ) : Bool :=
  match ringType i, ringType j with
  | some (x,a), some (y,b) => x != y || a == b
  | _, _ => true

theorem ok_sound {i j : ℕ} (h : compatible i j) : ok i j = true := by
  unfold ok
  cases e : ringType i with
  | none => rfl
  | some x =>
    cases f : ringType j with
    | none => rfl
    | some y =>
      rcases x with ⟨w,a⟩
      rcases y with ⟨u,b⟩
      by_cases hw : w = u
      · subst u
        simp [h w a b e f]
      · simp [hw]

def test (i j : ℕ) : Bool :=
  i == j || zle (if ok i j then (8,0) else (1,0)) (gap (xy i) (xy j))

def near (p : ZP) (i j : ℕ) : Bool := zle (8,0) (gap (xy i) (add p (xy j)))

def east : ZP := (sideZ,(0,0))
def north : ZP := ((0,0),sideZ)
def ne : ZP := (sideZ,sideZ)
def se : ZP := (sideZ,zneg sideZ)

set_option maxHeartbeats 1800000 in
theorem same_table : anchors.all (fun i => anchors.all (test i)) = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem east_table : anchors.all (fun i => anchors.all (near east i)) = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem north_table : anchors.all (fun i => anchors.all (near north i)) = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem ne_table : anchors.all (fun i => anchors.all (near ne i)) = true := by decide +kernel

set_option maxHeartbeats 1800000 in
theorem se_table : anchors.all (fun i => anchors.all (near se i)) = true := by decide +kernel

theorem bounds_table : anchors.all (fun k =>
    zle (-3,0) (xy k).1 && zle (xy k).1 (zsub sideZ (2,0)) &&
    zle (-3,0) (xy k).2 && zle (xy k).2 (zsub sideZ (2,0))) = true := by
  decide +kernel

end Jammed.Plane
