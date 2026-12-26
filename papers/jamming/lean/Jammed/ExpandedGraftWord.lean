import Jammed.PopulationGaps
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

/-! # Binary choices recovered from the complete cavity inventory -/

noncomputable section
namespace Jammed.Plane.Refinement
open Finset Jammed.Population

private def sevenCode : Bool ≃ Gaps.Pattern 5 :=
  Fintype.equivOfCardEq (by rw [Fintype.card_bool,Gaps.card_six])

private def seven (i : Bool) : Gaps.Filling :=
  .inr (.inr (.inr (.inr (.inr (sevenCode i)))))

private theorem seven_inj : Function.Injective seven := by
  intro a b he
  simp only [seven,Sum.inr.injEq] at he
  exact sevenCode.injective he

private theorem slots {a b h : ℕ} (hab : a+b ≤ h) :
    ∃ g : (Fin b → Bool) → Slots.Word Gaps.weight h (4*a+7*b), Function.Injective g := by
  obtain ⟨x⟩ : Nonempty (Gaps.Pattern 2) := Fintype.card_pos_iff.mp
    (by rw [Gaps.card_three]; decide)
  let z := h-(a+b)
  rw [show h = b+(a+z) by unfold z; omega]
  let f (u : Fin b → Bool) : Fin (b+(a+z)) → Gaps.Filling :=
    Fin.append (fun i => seven (u i))
      (Fin.append (fun _ : Fin a => .inr (.inl x)) (fun _ : Fin z => .inl ()))
  have hw (u : Fin b → Bool) :
      4*a+7*b = ∑ i, Gaps.weight (f u i) := by
    rw [Fin.sum_univ_add]
    simp only [f,Fin.append_left,Fin.append_right]
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,seven,Gaps.weight,sum_const,card_fin,smul_eq_mul]
    ring
  let g (u : Fin b → Bool) : Slots.Word Gaps.weight (b+(a+z)) (4*a+7*b) := ⟨f u,hw u⟩
  refine ⟨g,?_⟩
  intro u v he
  funext i
  apply seven_inj
  have hh := congrFun (congrArg Subtype.val he) (Fin.castAdd (a+z) i)
  simpa only [g,f,Fin.append_left] using hh

theorem binary_words {a b h : ℕ} (hab : a+b ≤ h) (d : ℕ) :
    ∃ f : (Fin (d+b) → Bool) → (Fin d → Bool) × Slots.Word Gaps.weight h (4*a+7*b),
      Function.Injective f := by
  obtain ⟨g,hg⟩ := slots hab
  let e := (Fin.appendEquiv (α := Bool) d b).symm
  exact ⟨fun u => ((e u).1,g (e u).2),fun _ _ he => e.injective (Prod.ext
    (Prod.mk.inj he).1 (hg (Prod.mk.inj he).2))⟩

end Jammed.Plane.Refinement
