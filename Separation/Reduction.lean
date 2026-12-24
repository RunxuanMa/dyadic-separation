import Separation.Alternative

/-! # Finite conical reduction with a dimension bound -/
noncomputable section
namespace Separation
variable {Z I : Type*} [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ Z] in
lemma dependence (a : I → Z) (S : Finset I)
    (h : ¬ LinearIndependent ℝ (fun i : S => a i)) :
    ∃ c : I → ℝ, ∑ i ∈ S, c i • a i = 0 ∧ ∃ i ∈ S, 0 < c i := by
  classical
  obtain ⟨g,hg,j,hj⟩ := Fintype.not_linearIndependent_iff.mp h
  let f (i) := if hi : i ∈ S then g ⟨i,hi⟩ else 0
  have hf : ∑ i ∈ S, f i • a i = 0 := by
    rw [← Finset.sum_attach]
    have hf' (i : S) : f i.val = g i := dif_pos i.property
    simp only [hf']
    exact hg
  have he : f j = g j := dif_pos j.property
  rcases hj.lt_or_gt with h|h
  · refine ⟨fun i => -f i,?_,j,j.property,by simpa [he] using h⟩
    simp only [neg_smul,Finset.sum_neg_distrib,hf,neg_zero]
  exact ⟨f,hf,j,j.property,he.symm ▸ h⟩

theorem conical_reduction (a : I → Z) (S : Finset I) (w : I → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) :
    ∃ U ⊆ S, U.card ≤ Module.finrank ℝ Z ∧ ∃ c : I → ℝ, (∀ i ∈ U, 0 < c i) ∧
      ∑ i ∈ U, c i • a i = ∑ i ∈ S, w i • a i := by
  classical
  induction S using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    by_cases hi : LinearIndependent ℝ (fun i : S => a i)
    · exact ⟨S,Finset.Subset.refl _,by simpa using hi.fintype_card_le_finrank,w,hw,rfl⟩
    obtain ⟨g,hg,j,hj,hp⟩ := dependence a S hi
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image S (fun k => g k / w k) ⟨j,hj⟩
    let m := g i / w i
    have hm0 : 0 < m := (div_pos hp (hw j hj)).trans_le (hm j hj)
    let u (k) := (m*w k - g k)/m
    have hu (k) (hk : k ∈ S) : 0 ≤ u k :=
      div_nonneg (sub_nonneg.mpr ((div_le_iff₀ (hw k hk)).mp (hm k hk))) hm0.le
    have hz : u i = 0 := by simp only [u,m,div_mul_cancel₀ _ (hw i hi).ne',sub_self,zero_div]
    let W := S.filter (fun k => 0 < u k)
    have hw' : W ⊂ S := ⟨Finset.filter_subset _ _,fun h =>
      (lt_irrefl (0:ℝ)) (hz ▸ (Finset.mem_filter.mp (h hi)).2)⟩
    obtain ⟨U,hU,hc,c,hc',he⟩ := ih W hw' u (fun k hk => (Finset.mem_filter.mp hk).2)
    refine ⟨U,hU.trans hw'.1,hc,c,hc',he.trans ?_⟩
    unfold W
    rw [Finset.sum_filter_of_ne (fun k hk hn =>
      lt_of_le_of_ne (hu k hk) (fun h => hn (by rw [← h,zero_smul])))]
    apply (smul_right_injective Z hm0.ne')
    dsimp only
    rw [Finset.smul_sum,Finset.smul_sum]
    simp only [smul_smul,u,mul_div_cancel₀ _ hm0.ne',sub_smul,Finset.sum_sub_distrib,hg,sub_zero]


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A forced row produces a positive dependence on at most dim X + 1 rows. -/
theorem small_dependence (A : I → X →L[ℝ] ℝ) (S : Finset I) {j : I} (hj : j ∈ S)
    (hz : ∀ v, (∀ i ∈ S, 0 ≤ A i v) → A j v = 0) :
    ∃ U ⊆ S, U.Nonempty ∧ U.card ≤ Module.finrank ℝ X + 1 ∧
      ∃ c : I → ℝ, (∀ i ∈ U, 0 < c i) ∧ ∀ v, ∑ i ∈ U, c i * A i v = 0 := by
  classical
  obtain ⟨w,hw,he⟩ := finite_dual (g := -A j) A S (fun v hv => by
    rw [ContinuousLinearMap.neg_apply,hz v hv,neg_zero])
  let f (i) := w i + if j = i then 1 else 0
  have hf (i) : 0 ≤ f i := add_nonneg (hw i) (by split <;> simp)
  have hf' : 0 < f j := by simpa [f] using add_pos_of_nonneg_of_pos (hw j) one_pos
  have hf0 (v) : ∑ i ∈ S, f i * A i v = 0 := by
    simp only [f,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,
      if_pos hj,he,ContinuousLinearMap.neg_apply,neg_add_cancel]
  let P := S.filter fun i => 0 < f i
  let a (i) : (X →ₗ[ℝ] ℝ) × ℝ := ((A i).toLinearMap,1)
  obtain ⟨U,hU,hcard,c,hc,heq⟩ := conical_reduction a P f (fun i hi => (Finset.mem_filter.mp hi).2)
  rw [show ∑ i ∈ P, f i • a i = ∑ i ∈ S, f i • a i from
    Finset.sum_filter_of_ne (fun i _ hn => lt_of_le_of_ne (hf i)
      (fun h => hn (by rw [← h,zero_smul])))] at heq
  have hs := congrArg Prod.snd heq
  simp only [Prod.snd_sum,Prod.smul_snd,smul_eq_mul,a,mul_one] at hs
  have hn : U.Nonempty := by
    have hpos : 0 < ∑ i ∈ S, f i := Finset.sum_pos' (fun i _ => hf i) ⟨j,hj,hf'⟩
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at hs
    exact hpos.ne hs
  refine ⟨U,hU.trans (Finset.filter_subset _ _),hn,?_,c,hc,fun v => ?_⟩
  · simpa [Module.finrank_prod,Module.finrank_linearMap] using hcard
  have h := congrArg (fun p : (X →ₗ[ℝ] ℝ) × ℝ => p.1 v) heq
  simpa only [Prod.fst_sum,Prod.smul_fst,a,LinearMap.sum_apply,LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe,smul_eq_mul,hf0] using h

end Separation
