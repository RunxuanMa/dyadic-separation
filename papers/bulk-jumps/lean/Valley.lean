/-!
# Integer certificate for the nested waves

The denominator of a height is `den`. The file uses Lean's kernel decision
procedure, without native evaluation or an external certificate.
-/
namespace BulkJumps.Valley

def scale : Nat := 100000000000
def den : Nat := scale * scale
def h : Nat := 53674779702
def d : Nat := 3353130759
def f : Nat := 29249581323

/-- Height factor on the last 33 vertices, multiplied by scale. -/
def z (l i : Nat) : Nat :=
  if i ≤ l ∨ (10 ≤ i+l ∧ i ≤ 10+l) ∨ (20 ≤ i+l ∧ i ≤ 20+l) ∨
      32 ≤ i+l ∨ (l = 4 ∧ i = 26) then scale
  else if 29 ≤ i+l ∧ i+3 ≤ 26+l then f
  else if 26 ≤ i+l ∧ i ≤ 26+l then d
  else 0

def p (j i : Nat) : Nat :=
  if j < 32 then
    if i ≤ j then den else if 64 ≤ i+j then h*scale else 0
  else if i < 32 then den
  else h*scale + (scale-h)*z (j-32) (i-32)

/-- Natural-number absolute difference. -/
def gap (u v : Nat) : Nat := (u-v) + (v-u)

def energy (j : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => energy j i + (gap (p j i) (p j (i+1)))^2

theorem ratio : 64^2 < 3 * 37^2 := by decide

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

theorem bounded : ∀ j : Fin 37, ∀ i : Fin 65, p j i ≤ den := by
  decide +kernel

theorem along : ∀ j : Fin 36, ∀ i : Fin 65, p j i ≤ p (j.val+1) i := by
  decide +kernel

theorem forward : ∀ j : Fin 36, ∀ i : Fin 64, p j i ≤ p (j.val+1) (i.val+1) := by
  decide +kernel

theorem backward : ∀ j : Fin 36, ∀ i : Fin 64, p j (i.val+1) ≤ p (j.val+1) i := by
  decide +kernel

theorem every_row :
    ∀ j : Fin 37, 12880981976 * den^2 < 10000000000 * energy j 64 := by
  decide +kernel

end BulkJumps.Valley
