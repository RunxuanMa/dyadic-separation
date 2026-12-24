import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Homogeneous error estimate on rows vanishing on a polyhedral cone.
The proof removes any row that can be strict. The residual image cone
meets the nonnegative orthant only at zero, so compactness supplies a
uniform linear constant. No dual multipliers or error bounds are assumed. -/
namespace Separation

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

open Set

private theorem pointed_bound {J : Type*} [Fintype J]
    (T : E →ₗ[ℝ] ((J → ℝ) × F))
    (hT : ∀ v, (∀ j, 0 ≤ (T v).1 j) → T v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v (ε : ℝ), 0 ≤ ε →
      (∀ j, -ε ≤ (T v).1 j) → ‖(T v).2‖ ≤ C * ε := by
  classical
  let K := Metric.sphere (0 : (J → ℝ) × F) 1 ∩ (LinearMap.range T : Set _)
  have hK : IsCompact K := (isCompact_sphere _ _).inter_right
    (LinearMap.range T).closed_of_finiteDimensional
  let U (b : {b : ℝ // 0 < b}) := ⋃ j : J, {x : (J → ℝ) × F | x.1 j < -b.val}
  have hOp : ∀ b, IsOpen (U b) := by
    intro b
    exact isOpen_iUnion (fun j => isOpen_lt ((continuous_apply j).comp continuous_fst)
      continuous_const)
  have cov : K ⊆ ⋃ b, U b := by
    rintro x ⟨hx, hr⟩
    obtain ⟨v,rfl⟩ := LinearMap.mem_range.mp hr
    have hn : ¬ ∀ j, 0 ≤ (T v).1 j := by
      intro h
      simp [hT v h] at hx
    push_neg at hn
    obtain ⟨j,hj⟩ := hn
    exact mem_iUnion.mpr ⟨⟨-(T v).1 j / 2, by linarith⟩,
      mem_iUnion.mpr ⟨j, show (T v).1 j < -(-(T v).1 j / 2) by linarith⟩⟩
  have hd : Directed (· ⊆ ·) U := by
    have hm : Antitone U := by
      intro a b hab x hx
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨j, lt_of_lt_of_le hj (neg_le_neg (show a.val ≤ b.val from hab))⟩
    exact fun a b => ⟨min a b, hm (min_le_left _ _), hm (min_le_right _ _)⟩
  letI : Nonempty {b : ℝ // 0 < b} := ⟨⟨1,one_pos⟩⟩
  obtain ⟨b,hb⟩ := hK.elim_directed_cover U hOp cov hd
  refine ⟨b.val⁻¹, inv_pos.mpr b.property, ?_⟩
  intro v ε he hv
  apply (norm_snd_le (T v)).trans
  by_cases ht : T v = 0
  · simpa [ht] using mul_nonneg (inv_pos.mpr b.property).le he
  have hp : 0 < ‖T v‖ := norm_pos_iff.mpr ht
  have hu : ‖T v‖⁻¹ • T v ∈ K := by
    refine ⟨?_, (LinearMap.range T).smul_mem _ (LinearMap.mem_range_self T v)⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hb hu)
  change ‖T v‖⁻¹ * (T v).1 j < -b.val at hj
  have hi := (inv_mul_lt_iff₀ hp).mp hj
  rw [inv_mul_eq_div, le_div_iff₀ b.property]
  linarith [hv j]

theorem cone_bound (A : I → E →L[ℝ] ℝ) (s : Finset I) (D : E →L[ℝ] F)
    (hz : ∀ v : E, (∀ i ∈ s, 0 ≤ A i v) → D v = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v (ε : ℝ), 0 ≤ ε →
      (∀ i ∈ s, -ε ≤ A i v) → ‖D v‖ ≤ C * ε := by
  classical
  refine Finset.strongInductionOn (p := fun t => (∀ v : E, (∀ i ∈ t, 0 ≤ A i v) → D v = 0) → ∃ C : ℝ, 0 < C ∧ ∀ v (ε : ℝ), 0 ≤ ε → (∀ i ∈ t, -ε ≤ A i v) → ‖D v‖ ≤ C * ε) s ?_ hz
  · intro s ih hz
    by_cases hw : ∃ w : E, (∀ j ∈ s, 0 ≤ A j w) ∧ ∃ i ∈ s, 0 < A i w
    · obtain ⟨w,hw,i,hi,hp⟩ := hw
      have hz' : ∀ v : E, (∀ j ∈ s.erase i, 0 ≤ A j v) → D v = 0 := by
        intro v hv
        let t := max 0 (-A i v / A i w)
        have ht : 0 ≤ t := le_max_left _ _
        have ht' : -A i v ≤ t * A i w :=
          (div_le_iff₀ hp).mp (le_max_right _ _)
        have h : ∀ j ∈ s, 0 ≤ A j (v + t • w) := by
          intro j hj
          rw [map_add, map_smul, smul_eq_mul]
          by_cases he : j = i
          · subst j; linarith
          exact add_nonneg (hv j (Finset.mem_erase.mpr ⟨he,hj⟩)) (mul_nonneg ht (hw j hj))
        simpa [map_add, map_smul, hz w hw] using hz (v + t • w) h
      obtain ⟨c,hc,hu⟩ := ih _ (Finset.erase_ssubset hi) hz'
      exact ⟨c,hc,fun v ε he hv => hu v ε he fun j hj => hv j (Finset.mem_of_mem_erase hj)⟩
    · let T : E →ₗ[ℝ] ((↥s → ℝ) × F) :=
        (LinearMap.pi (fun i : ↥s => (A i.val).toLinearMap)).prod D.toLinearMap
      have hT : ∀ v, (∀ j, 0 ≤ (T v).1 j) → T v = 0 := by
        intro v hv
        have h : ∀ i ∈ s, 0 ≤ A i v := fun i hi => hv ⟨i,hi⟩
        apply Prod.ext
        · funext i
          exact le_antisymm (le_of_not_gt fun hp => hw ⟨v,h,i.val,i.property,hp⟩)
            (h i.val i.property)
        · exact hz v h
      obtain ⟨c,hc,hu⟩ := pointed_bound T hT
      exact ⟨c,hc,fun v ε he hv => hu v ε he (fun j => hv j.val j.property)⟩

end Separation
