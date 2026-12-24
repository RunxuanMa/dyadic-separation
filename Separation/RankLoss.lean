import Separation.Continuation

/-! # A fractional leading loss forces rank loss in every continuing square basis -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact Quadratic
open scoped Classical
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

theorem rank_loss {p a : ℝ} (hp : p < 1) (ha : a ≠ 0)
    (hs : ∀ e ∈ T, x e.1 ≠ x e.2)
    {y : ℝ → V → E} (hy : Tendsto y (𝓝[>] 0) (𝓝 x))
    (hv : Tendsto (fun h => (score T x - score T (y h)) / h^p) (𝓝[>] 0) (𝓝 a))
    (U : Finset (Incidence V F)) (he : ∀ᶠ h : ℝ in 𝓝[>] 0, equations n b ((s+h)^2) U (y h) = 0) :
    ¬ Function.Bijective (restricted (rows x n) U) := by
  intro hr
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun h => s+h) (𝓝[>] 0) (𝓝 s) := by simpa using ht.const_add s
  have hx : equations n b (s^2) U x = 0 := by
    apply (eq_targets U).mpr
    have hl := (equations_analytic (n := n) (b := b) (s := 0) (x := x) U).continuousAt.tendsto.comp hy
    have hh := (targets_analytic U s).continuousAt.tendsto.comp h₁
    exact tendsto_nhds_unique (hl.congr' (he.mono fun _ h => (eq_targets U).mp h)) hh
  obtain ⟨z,hz,h0,_,hu⟩ := analytic_continuation U hx hr
  let l := Filter.map (fun h => s+h) (𝓝[>] (0:ℝ))
  have h2 : Tendsto (fun t => y (t-s)) l (𝓝 x) := by
    unfold l
    rw [tendsto_map'_iff]
    simpa [Function.comp_def] using hy
  have h3 : ∀ᶠ t in l, equations n b (t^2) U (y (t-s)) = 0 := by
    unfold l
    rw [eventually_map]
    simpa using he
  have hz' : ∀ᶠ h : ℝ in 𝓝[>] 0, y h = z (s+h) := by
    have h := eventually_map.mp (hu l _ h2 h3)
    simpa using h
  have hw := hz.differentiableAt.hasDerivAt.tendsto_slope_zero_right
  rw [h0] at hw
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have h4 := loss_limit (Distance.derivative hs) ht hpos hw
  have h5 := ((Real.continuous_rpow_const (sub_pos.mpr hp).le).tendsto 0).comp ht
  rw [Real.zero_rpow (sub_pos.mpr hp).ne'] at h5
  have h6 := h4.mul h5
  rw [mul_zero] at h6
  apply ha
  refine tendsto_nhds_unique hv (h6.congr' ?_)
  filter_upwards [hpos,hz'] with h hh h7
  simp only [Function.comp_apply,smul_inv_smul₀ hh.ne',add_zero,shift,add_sub_cancel,
    Real.rpow_sub hh,Real.rpow_one,h7]
  rw [← mul_div_assoc,div_mul_cancel₀ _ hh.ne']

end Separation.Geometry
