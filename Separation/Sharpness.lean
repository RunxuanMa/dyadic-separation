import Separation.Upper
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Sharpness for differentiable scores

The rows describe only the active constraints at the base configuration.
A feasible first-order ray and a lower supporting plane suffice to deduce
strict cone negativity from strict local optimality. A homogeneous error
bound for the augmented row system turns cone negativity into uniform
linear loss on the nonlinear feasible set.
-/

namespace Separation.Contact
variable {E F I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {A : I → E →L[ℝ] ℝ} {D : I → E →L[ℝ] F} {B : J → E →L[ℝ] ℝ}
variable {S : Finset I} {W : Finset J} {g : E →L[ℝ] ℝ} {f : E → ℝ}

/-- First-order feasible displacements generate feasible rays for the active rows. -/
theorem Cone.ray (D : I → E →L[ℝ] F) {v : E} (hv : Cone A B S W v)
    {t : ℝ} (ht : 0 ≤ t) : Feasible A D B S W (t • v) 0 := by
  constructor
  · intro i hi
    rw [map_smul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ht (hv.1 i hi)) (sq_nonneg _)
  · intro j hj
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg ht (hv.2 j hj)

/-- A strictly maximizing score with a lower supporting plane is negative
    to first order along every nonzero cone direction. -/
theorem strict_cone_negative
    (support : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : E, ‖z‖ < ρ → f 0 + g z ≤ f z)
    (strict : ∃ δ : ℝ, 0 < δ ∧ ∀ z : E, ‖z‖ < δ →
      Feasible A D B S W z 0 → z ≠ 0 → f z < f 0) :
    ∀ v, Cone A B S W v → v ≠ 0 → g v < 0 := by
  obtain ⟨ρ, hρ, hs⟩ := support
  obtain ⟨δ, hδ, h⟩ := strict
  intro v hv hv0
  let t := min ρ δ / (‖v‖ + 1)
  have hp : 0 < ‖v‖ + 1 := by positivity
  have ht : 0 < t := div_pos (lt_min hρ hδ) hp
  have hn : ‖t • v‖ < min ρ δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_lt_mul_of_pos_left (lt_add_one _) ht).trans_eq (div_mul_cancel₀ _ hp.ne')
  have hl := (hs (t • v) (lt_min_iff.mp hn).1).trans_lt
    (h (t • v) (lt_min_iff.mp hn).2 (hv.ray D ht.le) (smul_ne_zero ht.ne' hv0))
  rw [map_smul, smul_eq_mul] at hl
  exact lt_of_mul_lt_mul_left (by linarith : t * g v < t * 0) ht.le

private lemma remainder_at_zero (hd : HasFDerivAt f g 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : E, ‖z‖ < δ → |f z - f 0 - g z| ≤ ε * ‖z‖ := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    ((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).def hε)
  exact ⟨δ,hδ,fun z hz => by simpa [Real.norm_eq_abs] using
    (h (y := z) (by rwa [dist_zero_right]))⟩

/-- A pointwise upper estimate, with one endpoint at the base point. -/
theorem score_lipschitz (hd : HasFDerivAt f g 0) :
    ∃ L : ℝ, 0 < L ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ z : E, ‖z‖ < δ → |f 0 - f z| ≤ L * ‖z‖ := by
  obtain ⟨δ,hδ,h⟩ := remainder_at_zero hd one_pos
  refine ⟨‖g‖ + 1, by positivity, δ, hδ, ?_⟩
  intro z hz
  have h1 := abs_le.mp (h z hz)
  have h2 := g.le_opNorm z
  rw [Real.norm_eq_abs] at h2
  have h3 := abs_le.mp h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable [FiniteDimensional ℝ E]

/-- Adding the score row to a pointed system forces the augmented cone
    to be zero. A linear error bound then controls the entire displacement. -/
theorem augmented_bound (hneg : ∀ v, Cone A B S W v → v ≠ 0 → g v < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : E) (ε : ℝ), 0 ≤ ε →
      (∀ i ∈ S, -ε ≤ A i z) → (∀ j ∈ W, 0 ≤ B j z) → -ε ≤ g z → ‖z‖ ≤ C * ε := by
  let rows : (I ⊕ J) ⊕ Unit → E →L[ℝ] ℝ :=
    Sum.elim (Sum.elim A B) (fun _ => g)
  let T := (S.disjSum W).disjSum ({()} : Finset Unit)
  have hz : ∀ v : E, (∀ i ∈ T, 0 ≤ rows i v) → ContinuousLinearMap.id ℝ E v = 0 := by
    intro v hv
    change v = 0
    by_contra hne
    have hc : Cone A B S W v :=
      ⟨fun i hi => hv (.inl (.inl i))
        (Finset.inl_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr hi)),
       fun j hj => hv (.inl (.inr j))
        (Finset.inl_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hj))⟩
    exact (hneg v hc hne).not_ge (hv (.inr ()) (Finset.inr_mem_disjSum.mpr (by simp)))
  obtain ⟨C,hC,h⟩ := cone_bound rows T (ContinuousLinearMap.id ℝ E) hz
  refine ⟨C,hC,?_⟩
  intro z ε hε hp hw hg
  apply h z ε hε
  rintro ((i | j) | u) hu
  · exact hp i (Finset.inl_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hu))
  · exact (neg_nonpos.mpr hε).trans
      (hw j (Finset.inr_mem_disjSum.mp (Finset.inl_mem_disjSum.mp hu)))
  · exact hg


/-- Even on the nonlinear feasible set, the negative first variation
    absorbs every quadratic row error at sufficiently small norm. -/
theorem linearized_loss (D : I → E →L[ℝ] F)
    (hneg : ∀ v, Cone A B S W v → v ≠ 0 → g v < 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : E, ‖z‖ < δ →
      Feasible A D B S W z 0 → c * ‖z‖ ≤ -g z := by
  obtain ⟨C,hC,h⟩ := augmented_bound hneg
  obtain ⟨R,hR,hD⟩ := uniform_constant S (fun i R => ‖D i‖ ^ 2 ≤ R)
    (fun _ _ _ _ h₁ h₂ => h₂.trans h₁)
    (fun i _ => ⟨‖D i‖ ^ 2 + 1, by positivity, le_add_of_nonneg_right zero_le_one⟩)
  let c := (1/2 : ℝ) / C
  have hc : 0 < c := div_pos (by norm_num) hC
  have hCc : C * c = 1 / 2 := mul_div_cancel₀ _ hC.ne'
  refine ⟨c, hc, c/R, div_pos hc hR, ?_⟩
  intro z hz hf
  by_cases h0 : z = 0
  · simp [h0]
  by_contra! hb
  have hp : ∀ i ∈ S, -(c * ‖z‖) ≤ A i z := by
    intro i hi
    have hw : ‖D i z‖ ^ 2 ≤ c * ‖z‖ := calc
      _ ≤ (‖D i‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((D i).le_opNorm z) 2
      _ = ‖D i‖ ^ 2 * ‖z‖ ^ 2 := mul_pow _ _ _
      _ ≤ R * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (hD i hi) (sq_nonneg _)
      _ = (‖z‖ * R) * ‖z‖ := by ring
      _ ≤ c * ‖z‖ := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hR).mp hz).le (norm_nonneg _)
    linarith [hf.1 i hi]
  have hz' := h z (c * ‖z‖) (by positivity) hp hf.2 (by linarith)
  rw [← mul_assoc, hCc] at hz'
  linarith [norm_pos_iff.mpr h0]

/-- Strict cone negativity gives uniform linear loss for the actual score.
    No independence or genericity assumptions on the active rows are needed. -/
theorem sharpness (D : I → E →L[ℝ] F)
    (hneg : ∀ v, Cone A B S W v → v ≠ 0 → g v < 0) (hd : HasFDerivAt f g 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z : E, ‖z‖ < δ →
      Feasible A D B S W z 0 → c * ‖z‖ ≤ f 0 - f z := by
  obtain ⟨c,hc,δ,hδ,hl⟩ := linearized_loss D hneg
  have hhalf := half_pos hc
  obtain ⟨ρ,hρ,hr⟩ := remainder_at_zero hd hhalf
  refine ⟨c/2,hhalf,min ρ δ,lt_min hρ hδ,?_⟩
  intro z hz hf
  obtain ⟨hzρ,hzδ⟩ := lt_min_iff.mp hz
  linarith [(abs_le.mp (hr z hzρ)).2, hl z hzδ hf]

/-- For scores with a local lower supporting plane, strict local
    optimality and strict cone negativity are equivalent. -/
theorem strict_iff_cone_negative (D : I → E →L[ℝ] F) (hd : HasFDerivAt f g 0)
    (support : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z : E, ‖z‖ < ρ → f 0 + g z ≤ f z) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ z : E, ‖z‖ < δ →
      Feasible A D B S W z 0 → z ≠ 0 → f z < f 0) ↔
    (∀ v, Cone A B S W v → v ≠ 0 → g v < 0) := by
  refine ⟨strict_cone_negative support, ?_⟩
  intro hneg
  obtain ⟨c,hc,δ,hδ,hs⟩ := sharpness D hneg hd
  refine ⟨δ,hδ,?_⟩
  intro z hz hf hz0
  exact sub_pos.mp ((mul_pos hc (norm_pos_iff.mpr hz0)).trans_le (hs z hz hf))

end Separation.Contact

