import Std.Tactic

/-!
Integer certificate for the three horizontal translates in InfiniteJumps §5.
All distances are cleared of their denominators.  In particular, duplicating
a phase uses the actual offset -1, not its limit after division by N.
-/

namespace Separation.Square.InfiniteJumps

/-- `p` is the period N, `z` the horizontal step Z, `m` the initial phase.
The two outer cuts are taken with a small fixed margin. -/
structure Strip (p z m : Int) : Prop where
  size : 1000000 ≤ p
  even : p % 2 = 0
  lo : 27518078 * p < 100000000 * z
  hi : 100000000 * z < 27518080 * p
  left : p - 3*z + 4 ≤ 2*m
  right : 4*m + 8 ≤ p - 2*z

/-- The two middle cuts, with a margin at the first cut. -/
def OffCuts (p z m : Int) : Prop :=
  (2*m + 4 ≤ 37*z - 10*p ∨ 37*z - 10*p + 4 ≤ 2*m) ∧ m ≠ 4*z - p

/-- A lower bound on the integer in (10).  The baseline 1 holds everywhere.
Only the two strict open arcs are needed for the extra contributions. -/
def Label (p z x d : Int) : Prop :=
  d = 1 ∨ ∃ r : Int, let y := 2*x - r*p
                  (d = 3 ∧ -z < y ∧ y < z) ∨ (d = 2 ∧ p - 2*z < y ∧ y < 2*z)

/-- Lift the cyclic displacement from -1-l to l, modulo a half-period.
Both gaps are positive and strictly smaller than T = Z-1. -/
def Duplicate (p z l : Int) : Prop :=
  ∃ r g : Int, g = 2*l + 1 - r * (p/2) ∧
    0 < g ∧ g < z-1 ∧ 0 < p/2 - g ∧ p/2 - g < z-1

variable {p z m : Int}

theorem duplicate_next (h : Strip p z m) : Duplicate p z (m + 1*z) := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine ⟨1,_,rfl,?_⟩
  omega

theorem duplicate_18 (h : Strip p z m) (hlft : 2*m + 4 ≤ 37*z - 10*p) :
    Duplicate p z (m + (-18)*z) := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine ⟨-20,_,rfl,?_⟩
  omega

theorem duplicate_19 (h : Strip p z m) (hrgt : 37*z - 10*p + 4 ≤ 2*m) :
    Duplicate p z (m + (-19)*z) := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine ⟨-21,_,rfl,?_⟩
  omega

theorem label_baseline (p z m : Int) : Label p z m 1 := .inl rfl

theorem label_0 (h : Strip p z m) :
    Label p z (m + 0*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨0, Or.inl ⟨rfl, ?_⟩⟩
  omega

theorem label_2 (h : Strip p z m) :
    Label p z (m + (-2)*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-1, Or.inl ⟨rfl, ?_⟩⟩
  omega

theorem label_3 (h : Strip p z m) (h₃ : m < 4*z - p) :
    Label p z (m + (-3)*z) 2 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-2, Or.inr ⟨rfl, ?_⟩⟩
  omega

theorem label_4 (h : Strip p z m) :
    Label p z (m + (-4)*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-2, Or.inl ⟨rfl, ?_⟩⟩
  omega

theorem label_5 (h : Strip p z m) (h₅ : 4*z - p < m) :
    Label p z (m + (-5)*z) 2 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-3, Or.inr ⟨rfl, ?_⟩⟩
  omega

theorem label_6 (h : Strip p z m) :
    Label p z (m + (-6)*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-3, Or.inl ⟨rfl, ?_⟩⟩
  omega

theorem label_8 (h : Strip p z m) :
    Label p z (m + (-8)*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-4, Or.inl ⟨rfl, ?_⟩⟩
  omega

theorem label_9 (h : Strip p z m) :
    Label p z (m + (-9)*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-5, Or.inl ⟨rfl, ?_⟩⟩
  omega

theorem label_11 (h : Strip p z m) :
    Label p z (m + (-11)*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-6, Or.inl ⟨rfl, ?_⟩⟩
  omega

theorem label_13 (h : Strip p z m) :
    Label p z (m + (-13)*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-7, Or.inl ⟨rfl, ?_⟩⟩
  omega

theorem label_14 (h : Strip p z m) :
    Label p z (m + (-14)*z) 2 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-8, Or.inr ⟨rfl, ?_⟩⟩
  omega

theorem label_15 (h : Strip p z m) :
    Label p z (m + (-15)*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-8, Or.inl ⟨rfl, ?_⟩⟩
  omega

theorem label_17 (h : Strip p z m) :
    Label p z (m + (-17)*z) 3 := by
  obtain ⟨hp,he,hl,hu,ha,hb⟩ := h
  refine Or.inr ⟨-9, Or.inl ⟨rfl, ?_⟩⟩
  omega

end Separation.Square.InfiniteJumps
