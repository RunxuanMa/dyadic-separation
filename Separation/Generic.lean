import Separation.Chain

namespace Separation.Contact

open Set Filter Topology
variable {E F G I J L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {A : I → E →L[ℝ] ℝ} {D : I → E →L[ℝ] F} {B : J → E →L[ℝ] ℝ}
variable {S : Finset I} {W : Finset J}

theorem Cone.add_smul {v w : E} (hv : Cone A B S W v) (hw : Cone A B S W w)
    {t : ℝ} (ht : 0 ≤ t) : Cone A B S W (v + t • w) := by
  constructor
  · intro i hi
    rw [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (hv.1 i hi) (mul_nonneg ht (hw.1 i hi))
  · intro j hj
    rw [map_add, map_smul, smul_eq_mul]
    exact add_nonneg (hv.2 j hj) (mul_nonneg ht (hw.2 j hj))

/-- A single velocity simultaneously witnesses every nonvanishing test.
Add one good direction at a time. Openness preserves previous tests. -/
theorem simultaneous (A : I → E →L[ℝ] ℝ) (B : J → E →L[ℝ] ℝ)
    (S : Finset I) (W : Finset J) (T : Finset L) (Q : L → E →L[ℝ] G) :
    ∃ v, Cone A B S W v ∧ ∀ i ∈ T, Q i v = 0 → ∀ w, Cone A B S W w → Q i w = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp [Cone], by simp⟩
  | insert i T _ ih =>
    obtain ⟨v,hv,h⟩ := ih
    by_cases ok : Q i v = 0 → ∀ w, Cone A B S W w → Q i w = 0
    · exact ⟨v,hv,by simpa only [Finset.mem_insert, or_imp, forall_and, forall_eq] using And.intro ok h⟩
    push_neg at ok
    obtain ⟨hi,w,hw,hw'⟩ := ok
    have keep : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j ∈ T, Q j (v + t • w) = 0 → Q j v = 0 := by
      apply (eventually_all_finset T).mpr
      intro j _
      by_cases e : Q j v = 0
      · exact Eventually.of_forall fun _ _ => e
      have hc : Continuous (fun t : ℝ => Q j (v + t • w)) :=
        (Q j).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have he := (hc.continuousAt (x := (0:ℝ))).eventually_ne (y := 0) (by simpa using e)
      exact (he.filter_mono nhdsWithin_le_nhds).mono fun _ hh h0 => (hh h0).elim
    have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht,hkeep⟩ := (pos.and keep).exists
    refine ⟨v + t • w,hv.add_smul hw ht.le,?_⟩
    simp only [Finset.mem_insert, or_imp, forall_and, forall_eq]
    constructor
    · intro hz
      rw [map_add, hi, zero_add, map_smul] at hz
      exact (smul_ne_zero ht.ne' hw' hz).elim
    exact fun j hj he => h j hj (hkeep j hj he)

theorem simultaneous_pairs (A : I → E →L[ℝ] ℝ) (B : J → E →L[ℝ] ℝ)
    (S : Finset I) (W : Finset J) (Q : I → E →L[ℝ] F) :
    ∃ v, Cone A B S W v ∧
      (∀ i ∈ S, Q i v = 0 → ∀ w, Cone A B S W w → Q i w = 0) ∧
      (∀ j ∈ W, B j v = 0 → ∀ w, Cone A B S W w → B j w = 0) := by
  let R : I ⊕ J → E →L[ℝ] (F × ℝ) :=
    Sum.elim (fun i => (Q i).prod 0) (fun j => (0 : E →L[ℝ] F).prod (B j))
  obtain ⟨v,hv,h⟩ := simultaneous A B S W (S.disjSum W) R
  refine ⟨v,hv,?_,?_⟩
  · intro i hi hz w hw
    have h0 : R (.inl i) v = 0 := Prod.ext hz rfl
    exact congrArg Prod.fst (h (.inl i) (Finset.inl_mem_disjSum.mpr hi) h0 w hw)
  · intro j hj hz w hw
    have h0 : R (.inr j) v = 0 := Prod.ext rfl hz
    exact congrArg Prod.snd (h (.inr j) (Finset.inr_mem_disjSum.mpr hj) h0 w hw)
end Separation.Contact
