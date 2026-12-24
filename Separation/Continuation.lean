import Separation.MaximaCount
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.Analytic.Constructions
/-! # Parity of analytic crossings and continuation through a regular contact basis -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact Quadratic
open scoped Classical

/-- A sign test for two distinct analytic score germs defined on both sides. -/
theorem crossing_parity {f g : ℝ → ℝ} {s : ℝ} (hf : AnalyticAt ℝ f s)
    (hg : AnalyticAt ℝ g s) (hne : ¬ f =ᶠ[𝓝 s] g) :
    ∃ k : ℕ, analyticOrderAt (f-g) s = k ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0,
        let z := (f (s-h)-g (s-h)) * (f (s+h)-g (s+h))
        (z < 0 ↔ Odd k) ∧ (0 < z ↔ Even k) := by
  have hd := hf.sub hg
  have hh : ¬ ∀ᶠ t in 𝓝 s, (f-g) t = 0 := fun h =>
    hne (h.mono fun _ he => sub_eq_zero.mp he)
  obtain ⟨k,u,hu,hn,he⟩ := hd.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hh
  refine ⟨k,hd.analyticOrderAt_eq_natCast.mpr ⟨u,hu,hn,he⟩,?_⟩
  have h0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun h => s-h) (𝓝[>] 0) (𝓝 s) := by simpa using h0.const_sub s
  have hr : Tendsto (fun h => s+h) (𝓝[>] 0) (𝓝 s) := by simpa using h0.const_add s
  have hp := ((hu.continuousAt.tendsto.comp hl).mul
    (hu.continuousAt.tendsto.comp hr)).eventually_const_lt (mul_self_pos.mpr hn)
  filter_upwards [self_mem_nhdsWithin,hl.eventually he,hr.eventually he,hp] with h hh h1 h2 hp
  have hh' : 0 < h := hh
  change 0 < u (s-h) * u (s+h) at hp
  change ((f-g) (s-h) * (f-g) (s+h) < 0 ↔ _) ∧ (0 < (f-g) (s-h) * (f-g) (s+h) ↔ _)
  rw [h1,h2,smul_eq_mul,smul_eq_mul,show s-h-s = -h by ring,show s+h-s = h by ring,
    mul_mul_mul_comm]
  have hb := mul_pos (mul_pos (pow_pos hh' k) (pow_pos hh' k)) hp
  rcases Nat.even_or_odd k with e|e
  · rw [e.neg_pow]
    simp [hb,not_lt.mpr hb.le,e,Nat.not_odd_iff_even.mpr e]
  rw [e.neg_pow,neg_mul,neg_mul]
  simp [hb,not_lt.mpr hb.le,e,Nat.not_even_iff_odd.mpr e]

section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

lemma inverse_analytic {f : X → Y} {x : X} {A : X →L[ℝ] Y}
    (ha : AnalyticAt ℝ f x) (hd : HasStrictFDerivAt f A x) (hb : Function.Bijective A) :
    ∃ g : Y → X, AnalyticAt ℝ g (f x) ∧ (∀ᶠ y in 𝓝 x, g (f y) = y) ∧
      ∀ᶠ z in 𝓝 (f x), f (g z) = z := by
  let i := ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2)
  have h : HasStrictFDerivAt f (i : X →L[ℝ] Y) x := hd
  let e := h.toOpenPartialHomeomorph f
  have hx : x ∈ e.source := h.mem_toOpenPartialHomeomorph_source
  obtain ⟨p,hp⟩ := ha
  have h1 : p 1 = (continuousMultilinearCurryFin1 ℝ X Y).symm (i : X →L[ℝ] Y) :=
    (continuousMultilinearCurryFin1 ℝ X Y).eq_symm_apply.mpr
      (hp.hasFDerivAt.unique h.hasFDerivAt)
  refine ⟨e.symm,⟨_,e.hasFPowerSeriesAt_symm hx hp h1⟩,?_,?_⟩
  · exact (eventually_mem_set.mpr (e.open_source.mem_nhds hx)).mono fun _ hy => e.left_inv hy
  exact (eventually_mem_set.mpr (e.open_target.mem_nhds (e.map_source hx))).mono
    fun _ hy => e.right_inv hy
end

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

omit [FiniteDimensional ℝ E] [Fintype F] in
lemma equations_analytic (U : Finset (Incidence V F)) :
    AnalyticAt ℝ (equations n b s U) x := by
  apply analyticAt_pi_iff.mpr
  rintro ⟨e|w,_⟩
  · have hD := (D e).analyticAt x
    have he := ((innerSL ℝ (E := E)).analyticAt_bilinear (D e x,D e x)).comp
      (f := fun y => (D e y,D e y)) (hD.prod hD)
    change AnalyticAt ℝ (fun y => ‖D e y‖^2 - s) x
    simp_rw [← real_inner_self_eq_norm_sq]
    exact he.sub analyticAt_const
  exact ((B n w).analyticAt x).sub analyticAt_const

def targets (U : Finset (Incidence V F)) (t : ℝ) : U → ℝ :=
  fun i => Sum.elim (fun _ => t^2) (fun _ => 0) i.val

omit [Fintype F] [FiniteDimensional ℝ E] [Fintype V] in
lemma targets_analytic (U : Finset (Incidence V F)) (s : ℝ) :
    AnalyticAt ℝ (targets U) s := by
  apply analyticAt_pi_iff.mpr
  rintro ⟨e|w,_⟩
  · exact (analyticAt_id (𝕜 := ℝ) (z := s)).pow 2
  exact analyticAt_const

omit [Fintype F] [Fintype V] [FiniteDimensional ℝ E] in
lemma eq_targets (U : Finset (Incidence V F)) :
    equations n b (s^2) U x = 0 ↔ equations n b 0 U x = targets U s := by
  simp only [funext_iff]
  apply forall_congr'
  rintro ⟨e|w,_⟩ <;> simp [equations,targets,sub_eq_zero]

omit [Fintype F] in
/-- The analytic solution is unique among *any* selections converging to the regular
root. Neither continuity on a punctured interval nor a choice of optimal branch is needed. -/
theorem analytic_continuation (U : Finset (Incidence V F))
    (hx : equations n b (s^2) U x = 0)
    (hr : Function.Bijective (restricted (rows x n) U)) :
    ∃ z : ℝ → V → E, AnalyticAt ℝ z s ∧ z s = x ∧
      (∀ᶠ t in 𝓝 s, equations n b (t^2) U (z t) = 0) ∧
      ∀ (l : Filter ℝ) (y : ℝ → V → E), Tendsto y l (𝓝 x) →
        (∀ᶠ t in l, equations n b (t^2) U (y t) = 0) → y =ᶠ[l] z := by
  letI := FiniteDimensional.complete ℝ E
  obtain ⟨g,ha,hl,hq⟩ := inverse_analytic (equations_analytic (n := n) (b := b) (s := 0) U)
    (eqn_derivative U) hr
  have h0 := (eq_targets U).mp hx
  rw [h0] at ha hq
  have ht := targets_analytic U s
  refine ⟨g ∘ targets U,ha.comp ht,?_,?_,?_⟩
  · rw [Function.comp_apply,← h0]
    exact hl.self_of_nhds
  · filter_upwards [ht.continuousAt.eventually hq] with t he using (eq_targets U).mpr he
  intro l y hy he
  filter_upwards [hy.eventually hl,he] with t h1 h2
  rw [(eq_targets U).mp h2] at h1
  exact h1.symm

end Separation.Geometry
