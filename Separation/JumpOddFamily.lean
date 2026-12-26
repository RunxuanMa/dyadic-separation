import Separation.JumpOddTransfer

/-! # A common formulation for both parities of a square mesh -/
noncomputable section
namespace Separation.Square.JumpOdd
open Geometry Distance Filter Topology

/-- Every coordinate pair of the full mesh occurs. -/
def Covers {V : Type} (k : ℕ) (x : V → Plane) : Prop :=
  ∀ i j : ℕ, i < k → j < k → ∃ p : V, x p 0 = i / ((k:ℝ)-1) ∧ x p 1 = j / ((k:ℝ)-1)

/-- A strictly suboptimal isolated mesh and its better competitor. -/
def Witness (k : ℕ) (V : Type) [Fintype V] (x y : V → Plane) : Prop :=
  Fintype.card V = k^2 ∧ Covers k x ∧
  0 < 1 / ((k:ℝ)-1) ∧
  x ∈ levelAt N B (1 / ((k:ℝ)-1)) ∧
  (∀ᶠ z in 𝓝 x, z ∈ levelAt N B (1 / ((k:ℝ)-1)) → z = x) ∧
  x ∉ Trace N B ((1 / ((k:ℝ)-1))^2) ∧
  (∃ t : ℝ, 1 / ((k:ℝ)-1) < t ∧ y ∈ levelAt N B t) ∧
  score (allPairs V) x / 2 + (Fintype.card V : ℝ)^2 / 200000000000 ≤
  score (allPairs V) y / 2

def HasWitness (k : ℕ) : Prop :=
  ∃ (V : Type) (inst : Fintype V) (x y : V → Plane), @Witness k V inst x y

lemma even_coord {m i : ℕ} (hi : i < 2*m) :
    ∃ a : Fin m, ∃ u : Bool, JumpGrid.reflect m u a.val = i := by
  by_cases h : i < m
  · exact ⟨⟨i,h⟩,false,rfl⟩
  refine ⟨⟨2*m-1-i,by omega⟩,true,?_⟩
  simp only [JumpGrid.reflect,if_true,JumpGrid.length,
    Nat.cast_sub (by omega : i ≤ 2*m-1),Nat.cast_sub (by omega : 1 ≤ 2*m)]
  push_cast
  ring

lemma even_covers (m : ℕ) : Covers (2*m) JumpGrid.grid (V := JumpGrid.Site m) := by
  intro i j hi hj
  obtain ⟨a,u,hu⟩ := even_coord hi
  obtain ⟨b,v,hv⟩ := even_coord hj
  refine ⟨((a,b),u,v),?_⟩
  have he : ((2*m:ℕ):ℝ)-1 = JumpGrid.length m := by simp [JumpGrid.length]
  rw [he]
  exact ⟨congrArg (· / JumpGrid.length m) hu,congrArg (· / JumpGrid.length m) hv⟩

lemma odd_covers (m : ℕ) : Covers (2*m+1) grid (V := Site m) := by
  intro i j hi hj
  refine ⟨(⟨i,hi⟩,⟨j,hj⟩),?_⟩
  have he : ((2*m+1:ℕ):ℝ)-1 = length m := by simp [length]
  rw [he]
  exact ⟨rfl,rfl⟩

end Separation.Square.JumpOdd
