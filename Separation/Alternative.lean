import Separation.Hoffman

/-! # A finite theorem of alternatives and the active multiplier rule

Peel off one row by taking a supremum of admissible ratios.
The homogeneous error bound controls this supremum even when the
other rows imply the reverse of the row being removed.
-/
noncomputable section
namespace Separation
open Filter Set Topology
variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {A : I → X →L[ℝ] ℝ} {S : Finset I} {g p : X →L[ℝ] ℝ}

lemma peel_row (A : I → X →L[ℝ] ℝ) (S : Finset I)
    (h : ∀ v, (∀ i ∈ S, 0 ≤ A i v) → 0 ≤ p v → 0 ≤ g v) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ v, (∀ i ∈ S, 0 ≤ A i v) → a * p v ≤ g v := by
  classical
  let L := insert 0 {r | ∃ v, (∀ i ∈ S, 0 ≤ A i v) ∧ p v < 0 ∧ r = g v / p v}
  have h0 : (0:ℝ) ∈ L := Or.inl rfl
  have upper (w) (hw : ∀ i ∈ S, 0 ≤ A i w) (hp : 0 < p w) :
      g w / p w ∈ upperBounds L := by
    rintro r (rfl|⟨v,hv,hv',rfl⟩)
    · exact div_nonneg (h w hw hp.le) hp.le
    have ht := h ((p w) • v + (-p v) • w) (fun i hi => by
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      exact add_nonneg (mul_nonneg hp.le (hv i hi)) (mul_nonneg (by linarith) (hw i hi))) (by
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; linarith)
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at ht
    rw [div_le_iff_of_neg hv',div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith
  have hb : BddAbove L := by
    let B : Option I → X →L[ℝ] ℝ := fun i => i.elim (-g) A
    obtain ⟨C,hC,hb⟩ := cone_bound (fun i : Option (Option I) => i.elim p B)
      (insert none (insert (some none) (S.image (fun i => some (some i))))) g (by
      intro v hv
      have ht : ∀ i ∈ S, 0 ≤ A i v := fun i hi => hv (some (some i))
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem (fun i => some (some i)) hi)))
      have hp : 0 ≤ p v := hv none (Finset.mem_insert_self ..)
      have hg : 0 ≤ -g v := hv (some none) (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      exact le_antisymm (neg_nonneg.mp hg) (h v ht hp))
    refine ⟨C,?_⟩
    rintro _ (rfl|⟨v,hv,hv',rfl⟩)
    · exact hC.le
    by_cases hg : 0 ≤ g v
    · exact (div_nonpos_of_nonneg_of_nonpos hg hv'.le).trans hC.le
    have hh := hb v (-p v) (by linarith) (by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · simp
      rcases Finset.mem_insert.mp hj with rfl|hj
      · change - -p v ≤ -g v
        linarith
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      change - -p v ≤ A i v
      linarith [hv i hi])
    rw [Real.norm_eq_abs] at hh
    rw [div_le_iff_of_neg hv']
    linarith [(abs_le.mp hh).1]
  refine ⟨sSup L,le_csSup hb h0,fun v hv => ?_⟩
  rcases lt_trichotomy (p v) 0 with hp|hp|hp
  · exact (div_le_iff_of_neg hp).mp (le_csSup hb (show g v / p v ∈ L from Or.inr ⟨v,hv,hp,rfl⟩))
  · rw [hp,mul_zero]
    exact h v hv hp.ge
  exact (le_div_iff₀ hp).mp (csSup_le ⟨0,h0⟩ (upper v hv hp))


/-- Farkas' lemma in finite-row form. -/
theorem finite_dual (A : I → X →L[ℝ] ℝ) (S : Finset I)
    (h : ∀ v, (∀ i ∈ S, 0 ≤ A i v) → 0 ≤ g v) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ ∀ v, ∑ i ∈ S, w i * A i v = g v := by
  classical
  induction S using Finset.induction_on generalizing g with
  | empty =>
    refine ⟨fun _ => 0,fun _ => le_rfl,fun v => ?_⟩
    have hn := h (-v) (by simp)
    rw [map_neg] at hn
    rw [Finset.sum_empty]
    exact le_antisymm (h v (by simp)) (neg_nonneg.mp hn)
  | @insert i S hi ih =>
    obtain ⟨a,ha,hp⟩ := peel_row (p := A i) (g := g) A S (fun v hv hv' =>
      h v (by simpa [hv'] using hv))
    obtain ⟨w,hw,he⟩ := ih (g := g - a • A i) (fun v hv => by
      rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      exact sub_nonneg.mpr (hp v hv))
    refine ⟨fun j => if j = i then a else w j, fun j => by dsimp only;split; exact ha; exact hw j,fun v => ?_⟩
    simp only [Finset.sum_insert hi,if_true]
    have hh : ∑ j ∈ S, (if j = i then a else w j) * A j v = (g - a • A i) v := by
      rw [← he]
      exact Finset.sum_congr rfl fun j hj => by rw [if_neg (ne_of_mem_of_not_mem hj hi)]
    rw [hh,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,add_sub_cancel]

/-- Multipliers at a primal optimizer with no independence hypothesis. -/
theorem active_dual (A : I → X →L[ℝ] ℝ) (S : Finset I) (c : I → ℝ) {v : X}
    (hv : ∀ i ∈ S, c i ≤ A i v)
    (hg : ∀ y, (∀ i ∈ S, c i ≤ A i y) → g v ≤ g y) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ y, ∑ i ∈ S, w i * A i y = g y) ∧
      ∑ i ∈ S, w i * c i = g v := by
  classical
  let U := S.filter (fun i => A i v = c i)
  have h (z) (hz : ∀ i ∈ U, 0 ≤ A i z) : 0 ≤ g z := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ S, c i ≤ A i (v+t • z) := by
      apply (eventually_all_finset _).mpr
      intro i hi
      simp only [map_add,map_smul,smul_eq_mul]
      rcases (hv i hi).eq_or_lt with he|he
      · exact hp.mono fun t ht => he.trans_le (le_add_of_nonneg_right
          (mul_nonneg ht.le (hz i (Finset.mem_filter.mpr ⟨hi,he.symm⟩))))
      have hl := (ht.mul_const (A i z)).const_add (A i v)
      rw [zero_mul,add_zero] at hl
      exact (hl.eventually_const_lt he).mono fun _ h => h.le
    obtain ⟨t,h1,h2⟩ := (hp.and he).exists
    have hu := hg _ h2
    rw [map_add,map_smul,smul_eq_mul] at hu
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ t*g z) h1
  obtain ⟨w,hw,he⟩ := finite_dual A U h
  refine ⟨fun i => if A i v = c i then w i else 0,fun i => by dsimp only;split;exact hw i;exact le_rfl,?_,?_⟩
  · intro y
    simpa only [U,Finset.sum_filter,ite_mul,zero_mul] using he y
  rw [← he v]
  simp only [U,Finset.sum_filter,ite_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all only

end Separation
