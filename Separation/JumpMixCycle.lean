import Separation.JumpUniform

/-! # Cyclic shifts with bounded displacement on a square grid

Visit even labels in increasing order, then odd labels in decreasing
order. Consecutive labels, including the closing pair, differ by at most
two. The product of these cycles defines a transitive action on cells.
-/
noncomputable section
namespace Separation.Square.JumpWeights.Mix
open Finset

def foldAxis {m : ℕ} (i : Fin m) : Fin m :=
  ⟨if 2*i.val < m then 2*i.val else 2*(m-1-i.val)+1,by split <;> omega⟩

lemma foldAxis_injective {m : ℕ} : Function.Injective (foldAxis (m := m)) := by
  intro i j hij
  have h := congrArg Fin.val hij
  apply Fin.ext
  simp only [foldAxis] at h
  split_ifs at h <;> omega

def foldCell (m : ℕ) : Equiv.Perm (Cell m) :=
  Equiv.piCongrRight (fun _ => Equiv.ofBijective foldAxis
    ⟨foldAxis_injective,Finite.surjective_of_injective foldAxis_injective⟩)

variable {m k : ℕ} [NeZero m]

def move (s : Cell m) : Equiv.Perm (Cell m) :=
  ((foldCell m).symm.trans (Equiv.addRight s)).trans (foldCell m)

lemma move_add (s d i : Cell m) : move (s+d) i = move d (move s i) := by
  change foldCell m ((foldCell m).symm i + (s+d)) =
    foldCell m ((foldCell m).symm (foldCell m ((foldCell m).symm i + s)) + d)
  rw [Equiv.symm_apply_apply,add_assoc]

lemma sum_moves (i : Cell m) (f : Cell m → ℝ) : ∑ s : Cell m, f (move s i) = ∑ j, f j :=
  ((Equiv.addLeft ((foldCell m).symm i)).trans (foldCell m)).sum_comp f

omit [NeZero m] in
private lemma distance (i s : Fin m) (hs : s.val ≤ k) :
    |((foldAxis (i+s)).val:ℝ) - (foldAxis i).val| ≤ 2*k := by
  have h : (foldAxis (i+s)).val ≤ 2*k + (foldAxis i).val ∧
      (foldAxis i).val ≤ 2*k + (foldAxis (i+s)).val := by
    simp only [foldAxis,Fin.val_add_eq_ite]
    split_ifs <;> omega
  rw [abs_sub_le_iff]
  exact ⟨sub_le_iff_le_add.mpr (by exact_mod_cast h.1),
    sub_le_iff_le_add.mpr (by exact_mod_cast h.2)⟩

theorem move_near (s : Cell m) (hk : ∀ a, (s a).val ≤ k) (i : Cell m) :
    ‖grid m (move s i)-grid m i‖ ≤ 4*(k:ℝ)/m := by
  have hb (a : Fin 2) : |((move s i a).val:ℝ) - (i a).val| ≤ 2*k := by
    have h := distance ((foldCell m).symm i a) (s a) (hk a)
    change |((move s i a).val:ℝ) - (foldCell m ((foldCell m).symm i) a).val| ≤ 2*k at h
    rwa [Equiv.apply_symm_apply] at h
  have hc (a : Fin 2) : |(grid m (move s i)-grid m i) a| ≤ 2*(k:ℝ)/m := by
    change |((move s i a).val+(1:ℝ)/2)/m - ((i a).val+(1:ℝ)/2)/m| ≤ _
    rw [← sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]
    exact div_le_div_of_nonneg_right (hb a) (Nat.cast_nonneg _)
  refine (mass_ge _).trans ?_
  unfold mass
  refine (add_le_add (hc 0) (hc 1)).trans_eq ?_
  ring

end Separation.Square.JumpWeights.Mix
