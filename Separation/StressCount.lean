import Separation.Stress
import Separation.Obstruction

/-! # The binomial bound for the entire stress spectrum -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

open scoped Classical

theorem orientations (V : Type*) [Fintype V] :
    ∃ T : Finset (V × V), T.card = (Fintype.card V).choose 2 ∧
      (∀ i j, i ≠ j → (i,j) ∈ T ∨ (j,i) ∈ T) ∧ ∀ e ∈ T, e.1 ≠ e.2 := by
  let f := Fintype.equivFin V
  let S := (Finset.univ : Finset V).offDiag
  let T := S.filter fun e => f e.1 < f e.2
  let U := S.filter fun e => ¬ f e.1 < f e.2
  have hu : T.card = U.card := by
    apply Finset.card_bij (fun e _ => e.swap)
    · rintro ⟨i,j⟩ h
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
      obtain ⟨a,b,c⟩ := Finset.mem_offDiag.mp h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨b,a,c.symm⟩,not_lt.mpr h2.le⟩
    · exact fun _ _ _ _ h => Prod.swap_injective h
    rintro ⟨i,j⟩ h
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp h
    obtain ⟨a,b,c⟩ := Finset.mem_offDiag.mp h1
    exact ⟨(j,i),Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨b,a,c.symm⟩,
      lt_of_le_of_ne (le_of_not_gt h2) (fun he => c (f.injective he.symm))⟩,rfl⟩
  refine ⟨T,?_,?_,fun e he => (Finset.mem_offDiag.mp (Finset.mem_filter.mp he).1).2.2⟩
  · have ht : T.card + U.card = S.card := Finset.filter_card_add_filter_neg_card_eq_card (s := S) (p := fun e : V × V => f e.1 < f e.2)
    rw [← hu,show S.card = _ from Finset.offDiag_card _,Finset.card_univ] at ht
    rw [Nat.choose_two_right,Nat.mul_sub,Nat.mul_one]
    omega
  intro i j h
  rcases (f.injective.ne h).lt_or_gt with hl|hl
  · left
    exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,h⟩,hl⟩
  right
  exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _,Finset.mem_univ _,h.symm⟩,hl⟩

theorem stress_count (V : Type*) [Fintype V] (hi : StrictRoom n b) :
    Nat.card ↥(ObstructionLevels V n b) ≤
      ∑ j ∈ Finset.Icc 1 (Fintype.card V * Module.finrank ℝ E + 1),
        (Fintype.card V * Fintype.card F + (Fintype.card V).choose 2).choose j := by
  let L := ↥(ObstructionLevels V n b)
  obtain ⟨T,hT,hcov,_⟩ := orientations V
  let W := T.disjSum (Finset.univ : Finset (V × F))
  let J := Finset.Icc 1 (Fintype.card V * Module.finrank ℝ E + 1)
  let C := J.biUnion fun j => Finset.powersetCard j W
  have he (a : L) : ∃ x : V → E, ∃ U ∈ C, Stress x n b a.val U := by
    obtain ⟨x,hx⟩ := a.property
    obtain ⟨U,hU,hs,hc⟩ := sparse_stress hcov hx
    refine ⟨x,U,Finset.mem_biUnion.mpr ⟨U.card,Finset.mem_Icc.mpr
      ⟨Finset.card_pos.mpr hs.nonempty,hc⟩,Finset.mem_powersetCard.mpr ⟨?_,rfl⟩⟩,hs⟩
    rintro (e|w) hm
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_inter.mp (Finset.inl_mem_disjSum.mp (hU hm))).1
    exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
  choose x U hU hS using he
  have hinj : Function.Injective (fun a : L => (⟨U a,hU a⟩ : C)) := by
    intro a b' he
    have hh : U a = U b' := congrArg Subtype.val he
    exact Subtype.ext (support_unique hi (hh ▸ hS a : Stress (x a) n b a.val (U b')) (hS b')).1
  have hcard : W.card = Fintype.card V * Fintype.card F + (Fintype.card V).choose 2 := by
    simp [W,hT,add_comm]
  have hle : Nat.card L ≤ C.card := by
    simpa using Nat.card_le_card_of_injective _ hinj
  refine hle.trans (Finset.card_biUnion_le.trans ?_)
  simp only [Finset.card_powersetCard,hcard,J,le_refl]

end Separation.Geometry
