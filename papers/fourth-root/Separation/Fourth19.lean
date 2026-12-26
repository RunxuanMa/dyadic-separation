import Std

/-!
# The nineteen-site example in the square

This is the normalized integer row test over an arbitrary linearly ordered
commutative ring. For c = sqrt(3) the physical velocity at i is
(u_i, c v_i). Rows are positive multiples of the Euclidean first variations.
The predicates below implement parallel deletion, testing *all* velocities,
not just the three exhibited witnesses. No numerical linear algebra is used.
-/

namespace Separation.Fourth19
open Std Lean Grind
variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
set_option maxHeartbeats 20000000
set_option maxRecDepth 4096

abbrev Site := Fin 19
abbrev Vel (R : Type) := Site → R × R

inductive Kind where
  | x | y | up | down | rise | fall
  | left | right | bottom | top
deriving DecidableEq

structure Row where
  i : Site
  j : Site
  kind : Kind
deriving DecidableEq

def Row.eval (e : Row) (w : Vel R) : R :=
  let u := (w e.j).1 - (w e.i).1
  let v := (w e.j).2 - (w e.i).2
  match e.kind with
  | .x => u
  | .y => v
  | .up => u - v
  | .down => u + v
  | .rise => u - 3*v
  | .fall => u + 3*v
  | .left => (w e.i).1
  | .right => -(w e.i).1
  | .bottom => (w e.i).2
  | .top => -(w e.i).2

/-- A repeated label denotes a wall. -/
def Row.retain (e : Row) (w : Vel R) : Prop :=
  if e.i = e.j then e.eval w = 0 else w e.i = w e.j

def admissible (S : Row → Prop) (w : Vel R) : Prop :=
  ∀ e, S e → 0 ≤ e.eval w

def advance (R : Type) [CommRing R] [LE R] (S : Row → Prop) : Row → Prop :=
  fun e => S e ∧ ∀ w : Vel R, admissible S w → e.retain w

/-- A forced contact can be deleted, so this stage is neither open nor locked. -/
def progress (R : Type) [CommRing R] [LE R] (S : Row → Prop) : Prop :=
  ∃ e, S e ∧ e.i ≠ e.j ∧
    (∀ w : Vel R, admissible S w → e.eval w = 0) ∧
    (∃ w : Vel R, admissible S w ∧ ¬ e.retain w)

/-- All remaining contacts open strictly at a single admissible velocity. -/
def opens (R : Type) [CommRing R] [LE R] [LT R] (S : Row → Prop) : Prop :=
  ∃ w : Vel R, admissible S w ∧ ∀ e, S e → e.i ≠ e.j → 0 < e.eval w

def allRows : List Row := [
  ⟨0, 3, .up⟩, ⟨0, 6, .fall⟩, ⟨1, 2, .y⟩, ⟨1, 4, .down⟩,
  ⟨1, 6, .rise⟩, ⟨2, 4, .up⟩, ⟨2, 5, .down⟩, ⟨3, 7, .fall⟩,
  ⟨4, 5, .y⟩, ⟨4, 8, .rise⟩, ⟨5, 9, .x⟩, ⟨6, 7, .up⟩,
  ⟨6, 8, .down⟩, ⟨7, 8, .y⟩, ⟨7, 10, .x⟩, ⟨8, 11, .x⟩,
  ⟨9, 15, .x⟩, ⟨10, 11, .y⟩, ⟨10, 12, .down⟩, ⟨10, 13, .rise⟩,
  ⟨11, 12, .up⟩, ⟨11, 14, .fall⟩, ⟨12, 16, .rise⟩, ⟨12, 17, .fall⟩,
  ⟨13, 16, .down⟩, ⟨14, 15, .y⟩, ⟨14, 17, .up⟩, ⟨14, 18, .down⟩,
  ⟨15, 18, .up⟩, ⟨17, 18, .y⟩, ⟨0, 0, .left⟩, ⟨1, 1, .left⟩,
  ⟨2, 2, .left⟩, ⟨3, 3, .bottom⟩, ⟨5, 5, .top⟩, ⟨9, 9, .top⟩,
  ⟨13, 13, .bottom⟩, ⟨15, 15, .top⟩, ⟨16, 16, .right⟩, ⟨17, 17, .right⟩,
  ⟨18, 18, .right⟩]

def keptRows : List Row := [
  ⟨0, 3, .up⟩, ⟨0, 6, .fall⟩, ⟨1, 2, .y⟩, ⟨1, 4, .down⟩,
  ⟨1, 6, .rise⟩, ⟨2, 4, .up⟩, ⟨2, 5, .down⟩, ⟨3, 7, .fall⟩,
  ⟨4, 5, .y⟩, ⟨4, 8, .rise⟩, ⟨6, 7, .up⟩, ⟨6, 8, .down⟩,
  ⟨7, 8, .y⟩, ⟨7, 10, .x⟩, ⟨8, 11, .x⟩, ⟨10, 11, .y⟩,
  ⟨10, 12, .down⟩, ⟨10, 13, .rise⟩, ⟨11, 12, .up⟩, ⟨11, 14, .fall⟩,
  ⟨12, 16, .rise⟩, ⟨12, 17, .fall⟩, ⟨13, 16, .down⟩, ⟨14, 15, .y⟩,
  ⟨14, 17, .up⟩, ⟨14, 18, .down⟩, ⟨15, 18, .up⟩, ⟨17, 18, .y⟩,
  ⟨0, 0, .left⟩, ⟨1, 1, .left⟩, ⟨2, 2, .left⟩, ⟨3, 3, .bottom⟩,
  ⟨5, 5, .top⟩, ⟨13, 13, .bottom⟩, ⟨15, 15, .top⟩, ⟨16, 16, .right⟩,
  ⟨17, 17, .right⟩, ⟨18, 18, .right⟩]

def initial : Row → Prop := (· ∈ allRows)
def residual : Row → Prop := (· ∈ keptRows)

theorem keptRows_spec : keptRows = allRows.filter (fun e => e.i != 9 && e.j != 9) := by
  decide

def first : Vel R := fun i =>
  match i.val with
  | 0 => (0, 0)
  | 1 => (0, 0)
  | 2 => (0, 0)
  | 3 => (0, 0)
  | 4 => (0, 0)
  | 5 => (0, 0)
  | 6 => (0, 0)
  | 7 => (0, 0)
  | 8 => (0, 0)
  | 9 => (0, -1)
  | 10 => (0, 0)
  | 11 => (0, 0)
  | 12 => (0, 0)
  | 13 => (0, 0)
  | 14 => (0, 0)
  | 15 => (0, 0)
  | 16 => (0, 0)
  | 17 => (0, 0)
  | _ => (0, 0)

def second : Vel R := fun i =>
  match i.val with
  | 0 => (0, -4)
  | 1 => (0, -4)
  | 2 => (1, 8)
  | 3 => (4, 0)
  | 4 => (-4, 0)
  | 5 => (12, 0)
  | 6 => (0, -4)
  | 7 => (4, 0)
  | 8 => (-4, 0)
  | 9 => (0, 0)
  | 10 => (4, 0)
  | 11 => (-4, 0)
  | 12 => (0, 4)
  | 13 => (4, 0)
  | 14 => (-4, 0)
  | 15 => (-12, 0)
  | 16 => (0, 4)
  | 17 => (0, 4)
  | _ => (-1, 8)

def third : Vel R := fun i =>
  match i.val with
  | 0 => (0, 0)
  | 1 => (0, 2)
  | 2 => (0, 0)
  | 3 => (0, 0)
  | 4 => (0, 1)
  | 5 => (0, 0)
  | 6 => (1, 1)
  | 7 => (1, 1)
  | 8 => (1, 0)
  | 9 => (0, 0)
  | 10 => (2, 1)
  | 11 => (2, 0)
  | 12 => (-1, 1)
  | 13 => (3, 0)
  | 14 => (3, 1)
  | 15 => (0, 0)
  | 16 => (0, 0)
  | 17 => (0, 2)
  | _ => (0, 0)

def Kernel0 (w : Vel R) : Prop :=
    (w 0).1 = 0 ∧
    (w 0).2 = 0 ∧
    (w 1).1 = 0 ∧
    (w 1).2 = 0 ∧
    (w 2).1 = 0 ∧
    (w 2).2 = 0 ∧
    (w 3).1 = 0 ∧
    (w 3).2 = 0 ∧
    (w 4).1 = 0 ∧
    (w 4).2 = 0 ∧
    (w 5).1 = 0 ∧
    (w 5).2 = 0 ∧
    (w 6).1 = 0 ∧
    (w 6).2 = 0 ∧
    (w 7).1 = 0 ∧
    (w 7).2 = 0 ∧
    (w 8).1 = 0 ∧
    (w 8).2 = 0 ∧
    (w 9).1 = 0 ∧
    (w 9).2 ≤ 0 ∧
    (w 10).1 = 0 ∧
    (w 10).2 = 0 ∧
    (w 11).1 = 0 ∧
    (w 11).2 = 0 ∧
    (w 12).1 = 0 ∧
    (w 12).2 = 0 ∧
    (w 13).1 = 0 ∧
    (w 13).2 = 0 ∧
    (w 14).1 = 0 ∧
    (w 14).2 = 0 ∧
    (w 15).1 = 0 ∧
    (w 15).2 = 0 ∧
    (w 16).1 = 0 ∧
    (w 16).2 = 0 ∧
    (w 17).1 = 0 ∧
    (w 17).2 = 0 ∧
    (w 18).1 = 0 ∧
    (w 18).2 = 0

theorem frozen0 (w : Vel R) (h : admissible initial w) : Kernel0 w := by
  simp only [admissible, initial, allRows, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, Row.eval] at h
  unfold Kernel0
  grind (splits := 60)

def Kernel1 (w : Vel R) : Prop :=
    (w 0).1 = 0 ∧
    (w 0).2 = -(w 3).1 ∧
    (w 1).1 = 0 ∧
    (w 1).2 = -(w 3).1 ∧
    (w 3).2 = 0 ∧
    (w 4).1 = -(w 3).1 ∧
    (w 4).2 = 0 ∧
    (w 5).2 = 0 ∧
    (w 6).1 = 0 ∧
    (w 6).2 = -(w 3).1 ∧
    (w 7).1 = (w 3).1 ∧
    (w 7).2 = 0 ∧
    (w 8).1 = -(w 3).1 ∧
    (w 8).2 = 0 ∧
    (w 10).1 = (w 3).1 ∧
    (w 10).2 = 0 ∧
    (w 11).1 = -(w 3).1 ∧
    (w 11).2 = 0 ∧
    (w 12).1 = 0 ∧
    (w 12).2 = (w 3).1 ∧
    (w 13).1 = (w 3).1 ∧
    (w 13).2 = 0 ∧
    (w 14).1 = -(w 3).1 ∧
    (w 14).2 = 0 ∧
    (w 15).2 = 0 ∧
    (w 16).1 = 0 ∧
    (w 16).2 = (w 3).1 ∧
    (w 17).1 = 0 ∧
    (w 17).2 = (w 3).1

theorem frozen1 (w : Vel R) (h : admissible residual w) : Kernel1 w := by
  simp only [admissible, residual, keptRows, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, Row.eval] at h
  unfold Kernel1
  grind (splits := 60)


theorem first_ok : admissible initial (first : Vel R) := by
  simp [admissible, initial, allRows, first, Row.eval]
  <;> grind (splits := 60)

theorem second_ok : admissible residual (second : Vel R) := by
  simp [admissible, residual, keptRows, second, Row.eval]
  <;> grind (splits := 60)

theorem first_step : advance R initial = residual := by
  funext e
  apply propext
  constructor
  · rintro ⟨he,h⟩
    have keep := h first first_ok
    unfold residual
    rw [keptRows_spec, List.mem_filter]
    refine ⟨he,?_⟩
    have h₀ : ∀ f ∈ allRows, f.retain (first : Vel R) → (f.i != 9 && f.j != 9) = true := by
      simp [allRows, Row.retain, Row.eval, first]
      <;> grind
    exact h₀ _ he keep
  · intro he
    have hm := he
    unfold residual at hm
    rw [keptRows_spec, List.mem_filter] at hm
    refine ⟨hm.1,?_⟩
    intro w hw
    have hk := frozen0 w hw
    have h₁ : ∀ f ∈ keptRows, f.retain w := by
      unfold Kernel0 at hk
      simp [keptRows, Row.retain, Row.eval, Prod.ext_iff]
      <;> grind (splits := 90)
    exact h₁ _ he

theorem stage_zero : progress R initial := by
  refine ⟨⟨5,9,.x⟩,by unfold initial; decide,by decide,?_,first,first_ok,?_⟩
  · intro w hw
    have h := frozen0 w hw
    unfold Kernel0 at h
    simp only [Row.eval]
    grind
  · simp [Row.retain, first]
    <;> grind

theorem stage_one : progress R residual := by
  refine ⟨⟨0,3,.up⟩,by unfold residual; decide,by decide,?_,second,second_ok,?_⟩
  · intro w hw
    have h := frozen1 w hw
    unfold Kernel1 at h
    simp only [Row.eval]
    grind
  · simp [Row.retain, second]
    <;> grind

theorem stage_two : opens R (advance R residual) := by
  have key : ∀ e ∈ keptRows, e.retain (second : Vel R) →
      0 ≤ e.eval (third : Vel R) ∧ (e.i ≠ e.j → 0 < e.eval (third : Vel R)) := by
    simp [keptRows, Row.retain, second, third, Row.eval]
    <;> grind (splits := 90)
  exact ⟨third, fun e h => (key e h.1 (h.2 second second_ok)).1,
    fun e h => (key e h.1 (h.2 second second_ok)).2⟩

/-- The first two cones have forced but removable contacts.
After those two deletions a single velocity opens every remaining contact. -/
theorem depth_two :
    progress R initial ∧ progress R (advance R initial) ∧
    opens R (advance R (advance R initial)) := by
  rw [first_step]
  exact ⟨stage_zero,stage_one,stage_two⟩

end Separation.Fourth19
