import Jammed.GeneralTopology

/-! # The complete first-order test for fixed-box jamming

Normalize secants to have sup norm one. A convergent subsequence then produces
a nonzero velocity whenever the point is not isolated. The contact expansion
itself uses squared Euclidean distances.
-/

noncomputable section
namespace Jammed
open Filter Topology Metric

variable {I A : Type*} [Fintype A] {W q : ℝ} {x v : I → A → ℝ}

/-- A limiting direction of feasible secants satisfies every first-order row. -/
theorem Motion.of_secants {u : ℕ → I → A → ℝ} {t : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (ht : Tendsto t atTop (𝓝 0))
    (hp : ∀ n, 0 < t n) (hf : ∀ n, Feasible W q (x + t n • u n)) : Motion W q x v := by
  have hc (i : I) (a : A) : Tendsto (fun n => u n i a) atTop (𝓝 (v i a)) :=
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu i) a
  constructor
  · intro i a ha
    apply ge_of_tendsto (hc i a)
    refine Eventually.of_forall fun n => ?_
    have h := ((hf n).box i a).1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, zero_add] at h
    exact nonneg_of_mul_nonneg_right h (hp n)
  · intro i a ha
    apply le_of_tendsto (hc i a)
    refine Eventually.of_forall fun n => ?_
    have h := ((hf n).box i a).2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ha, add_le_iff_nonpos_right] at h
    exact nonpos_of_mul_nonpos_right h (hp n)
  · intro i j hij he
    have h₁ := ((continuous_pairRate x i j).tendsto v).comp hu
    have h₂ := ((continuous_distSq i j).tendsto v).comp hu
    have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul h₁).add (ht.mul h₂)
    have hl : 0 ≤ 2 * PairRate x v i j + 0 * DistSq v i j := by
      apply ge_of_tendsto h
      refine Eventually.of_forall fun n => ?_
      have e := (hf n).sep i j hij
      rw [distSq_step, he, le_add_iff_nonneg_right] at e
      exact nonneg_of_mul_nonneg_right e (hp n)
    linarith only [hl]

variable [Finite I]

/-- Triviality of the velocity cone implies local uniqueness of the centres. -/
theorem Rigid.isolated (hr : Rigid W q x) : Isolated W q x := by
  classical
  letI := Fintype.ofFinite I
  by_contra hn
  have hcl : x ∈ closure {y | Feasible W q y ∧ y ≠ x} := by
    rw [mem_closure_iff_frequently]
    intro h
    apply hn
    filter_upwards [h] with y hy hf
    exact by_contradiction fun he => hy ⟨hf, he⟩
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  let t (n : ℕ) := ‖y n - x‖
  let u (n : ℕ) := (t n)⁻¹ • (y n - x)
  have hp (n : ℕ) : 0 < t n := norm_pos_iff.mpr (sub_ne_zero.mpr (hy n).2)
  have hu (n : ℕ) : u n ∈ sphere 0 1 := by
    rw [mem_sphere, dist_zero_right]
    exact (norm_smul_of_nonneg (inv_nonneg.mpr (hp n).le) _).trans (inv_mul_cancel₀ (hp n).ne')
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (hlim.sub (tendsto_const_nhds (x := x))).norm
  have hf (n : ℕ) : Feasible W q (x + t n • u n) := by
    dsimp only [u]
    rw [smul_inv_smul₀ (hp n).ne', add_comm, sub_add_cancel]
    exact (hy n).1
  obtain ⟨w, hw, f, hmono, hl⟩ := (isCompact_sphere (0 : I → A → ℝ) 1).tendsto_subseq hu
  have hm : Motion W q x w := Motion.of_secants hl (ht.comp hmono.tendsto_atTop)
    (fun n => hp (f n)) (fun n => hf (f n))
  rw [hr.eq_zero hm, mem_sphere, dist_self] at hw
  exact zero_ne_one hw

theorem rigid_iff_isolated (hx : Feasible W q x) : Rigid W q x ↔ Isolated W q x :=
  ⟨fun hr => hr.isolated, fun hi => hi.rigid hx⟩

end Jammed
