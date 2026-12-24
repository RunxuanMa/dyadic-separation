import Separation.Persistence

/-! # A square independent subsystem from an injective finite row family -/
noncomputable section
namespace Separation.Quadratic
open Set Filter Topology
variable {X I J : Type*} {u : I → X → ℝ} {m : ℕ}


variable [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

def restricted (A : I → X →L[ℝ] ℝ) (U : Finset I) :=
  ContinuousLinearMap.pi fun i : U => A i.val

omit [FiniteDimensional ℝ X] in
theorem square_subsystem (A : I → X →L[ℝ] ℝ) (S : Finset I)
    (hs : ∀ v, (∀ i ∈ S, A i v = 0) → v = 0) :
    ∃ U ⊆ S, U.card = Module.finrank ℝ X ∧ Function.Surjective (restricted A U) := by
  classical
  let sep (U : Finset I) := ∀ v, (∀ i ∈ U, A i v = 0) → v = 0
  have h : ∃ m, ∃ U ⊆ S, sep U ∧ U.card = m := ⟨_,S,Finset.Subset.refl _,hs,rfl⟩
  obtain ⟨U,hU,hu,he⟩ := Nat.find_spec h
  have hi : Function.Injective (restricted A U) := by
    intro x y he
    apply sub_eq_zero.mp
    exact hu _ fun i hi => by
      rw [map_sub,sub_eq_zero]
      exact congrFun he ⟨i,hi⟩
  have hinterp (j : U) : ∃ v, restricted A U v = Pi.single j 1 := by
    have hn : ¬ sep (U.erase j.val) := by
      intro hh
      have ha : Nat.find h ≤ (U.erase j.val).card :=
        Nat.find_min' h ⟨_,(Finset.erase_subset _ _).trans hU,hh,rfl⟩
      exact (Finset.card_erase_lt_of_mem j.property).not_ge (he.le.trans ha)
    unfold sep at hn
    push_neg at hn
    obtain ⟨w,hw,hne⟩ := hn
    have hj : A j.val w ≠ 0 := by
      intro hj
      apply hne
      apply hu
      intro i hi
      by_cases e : i = j.val
      · rwa [e]
      exact hw _ (Finset.mem_erase.mpr ⟨e,hi⟩)
    refine ⟨(A j.val w)⁻¹ • w,?_⟩
    funext k
    change A k.val _ = _
    rw [map_smul,smul_eq_mul]
    by_cases hkj : k = j
    · subst k
      rw [Pi.single_eq_same,inv_mul_cancel₀ hj]
    rw [Pi.single_eq_of_ne hkj,hw _ (Finset.mem_erase.mpr
      ⟨fun e => hkj (Subtype.ext e),k.property⟩),mul_zero]
  choose v hv using hinterp
  have hs' : Function.Surjective (restricted A U) := by
    intro y
    refine ⟨∑ j, y j • v j,?_⟩
    rw [map_sum]
    simp only [map_smul,hv]
    conv_rhs => rw [← Finset.univ_sum_single y]
    apply Finset.sum_congr rfl
    intro j _
    funext k
    by_cases h : k = j
    · subst k
      simp
    simp [Pi.single_eq_of_ne h]
  have hdim := (LinearEquiv.ofBijective (restricted A U).toLinearMap ⟨hi,hs'⟩).finrank_eq
  refine ⟨U,hU,?_,hs'⟩
  simpa [Module.finrank_pi] using hdim.symm

end Separation.Quadratic
