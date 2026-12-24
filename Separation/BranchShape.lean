import Separation.Curvature
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Slope

/-! # From an advancing tangent to strict convexity on an interval -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact

/-- Any failure of strict convexity yields an upper supporting line at
an interior maximum of the difference from an affine function. -/
lemma strict_chords {I : Set ℝ} {f : ℝ → ℝ} (hc : Convex ℝ I)
    (hf : ContinuousOn f I)
    (hm : ∀ t ∈ I, ∀ p : ℝ, ¬ IsLocalMax (fun r => f r - p*r) t) :
    StrictConvexOn ℝ I f := by
  refine strictConvexOn_iff_slope_strict_mono_adjacent.mpr ⟨hc,?_⟩
  intro x y z hx hz hxy hyz
  by_contra! hn
  let p := (f y - f x) / (y - x)
  let g := fun r => f r - p*r
  have he : g x = g y := by
    have h : p * (y-x) = f y - f x := div_mul_cancel₀ _ (sub_pos.mpr hxy).ne'
    unfold g
    linarith
  have hg : g z ≤ g y := by
    have h : f z - f y ≤ p * (z-y) := (div_le_iff₀ (sub_pos.mpr hyz)).mp hn
    unfold g
    linarith
  have hs : Icc x z ⊆ I := hc.ordConnected.out hx hz
  have hgc : ContinuousOn g (Icc x z) :=
    (hf.mono hs).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (hxy.trans hyz).le) hgc
  rcases le_or_gt (g t) (g y) with h|h
  · have hm' : IsMaxOn g (Icc x z) y := fun r hr => (hmax hr).trans h
    exact hm y (hs ⟨hxy.le,hyz.le⟩) p (hm'.isLocalMax (Icc_mem_nhds hxy hyz))
  have hxt := lt_of_le_of_ne ht.1 (fun h' => h.ne (h' ▸ he.symm : g y = g t))
  have htz := lt_of_le_of_ne ht.2 (fun h' => h.not_ge (h' ▸ hg : g t ≤ g y))
  exact hm t (hs ht) p (hmax.isLocalMax (Icc_mem_nhds hxt htz))

variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

omit [FiniteDimensional ℝ E] in
lemma no_upper_line (H : LeftData T n b s) {f : ℝ → V → E}
    (hx : Old T n b s (f s)) (he : (pairs (active (f s) n b (s^2))).Nonempty)
    (hf : DifferentiableAt ℝ f s) (hy : ∀ᶠ r in 𝓝 s, Old T n b r (f r))
    (p : ℝ) : ¬ IsLocalMax (fun r => best T n b r - p*r) s := by
  intro hm
  let v := deriv f s
  let w := fun h : ℝ => h⁻¹ • (f (s+h) - f s)
  have ht : Tendsto (fun h : ℝ => s+h) (𝓝[>] 0) (𝓝 s) := by
    have ht0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht0.const_add s
  have hw : Tendsto w (𝓝[>] 0) (𝓝 v) := hf.hasDerivAt.tendsto_slope_zero_right
  have hy' : ∀ᶠ h : ℝ in 𝓝[>] 0, Old T n b (s+h) (f s + h • w h) := by
    filter_upwards [ht.eventually hy,self_mem_nhdsWithin] with h hh h0
    rwa [show h • w h = f (s+h)-f s from smul_inv_smul₀
      (ne_of_gt (show 0 < h from h0)) _,add_comm (f s),sub_add_cancel]
  have ha := advance_limit le_rfl hw (hy'.mono fun _ h => h.1)
  have hd : HasDerivAt (best T n b) (gradient T (f s) v) s := by
    have d : HasFDerivAt (shift T (f s)) (gradient T (f s)) (f s - f s) := by
      rw [sub_self]
      exact Distance.derivative (H.sep hx)
    have h := d.comp_hasDerivAt s (hf.hasDerivAt.sub_const (f s))
    apply h.congr_of_eventuallyEq
    filter_upwards [hy] with r hr
    simpa only [Function.comp_apply,shift,add_comm (f s),sub_add_cancel] using hr.2.symm
  have hl : gradient T (f s) v = p := by
    have hn := hm.hasDerivAt_eq_zero (hd.sub ((hasDerivAt_id' s).const_mul p))
    simpa [sub_eq_zero] using hn
  have hs := second_variation (H.sep hx) (l := 𝓝[>] 0) le_rfl (tendsto_const_nhds (x := v))
  have hn : curvature T (f s) v ≤ 0 := by
    apply le_of_tendsto hs
    filter_upwards [advance_ray H.pos hx.1 ha,ht.eventually hm] with h hh hu
    change best T n b (s+h) - p*(s+h) ≤ best T n b s - p*s at hu
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg h)
    rw [hx.2,hl]
    linarith [H.max hh]
  exact (advance_curvature H hx ha he).not_ge hn

omit [FiniteDimensional ℝ E] in
lemma wall_unique (H : LeftData T n b s) (hx : Old T n b s x)
    (he : ¬ (pairs (active x n b (s^2))).Nonempty) {y : V → E}
    (hw : ∀ w ∈ walls (active x n b (s^2)), B n w y = b w.2) : x = y := by
  by_contra hn
  have hz (w) (h : w ∈ walls (active x n b (s^2))) : B n w x = b w.2 := (mem_walls _ _).mp h
  have h₁ := H.negative hx (x-y) ⟨fun e h => (he ⟨e,h⟩).elim,fun w h => by
    rw [map_sub,hz w h,hw w h,sub_self]⟩ (sub_ne_zero.mpr hn)
  have h₂ := H.negative hx (y-x) ⟨fun e h => (he ⟨e,h⟩).elim,fun w h => by
    rw [map_sub,hz w h,hw w h,sub_self]⟩ (sub_ne_zero.mpr (Ne.symm hn))
  rw [map_sub] at h₁ h₂
  linarith

omit [FiniteDimensional ℝ E] in
lemma vertex_of_slack (H : LeftData T n b s) (hx : Old T n b s x)
    (he : ¬ (pairs (active x n b (s^2))).Nonempty) (i : V) :
    x i ∈ Set.extremePoints ℝ (container n b) := by
  classical
  refine mem_extremePoints_iff_left.mpr ⟨hx.1.2 i,?_⟩
  rintro y hy z hz ⟨p,q,hp,hq,hs,he'⟩
  let u := Function.update x i y
  have hu : x = u := by
    apply wall_unique H hx he
    rintro ⟨j,w⟩ h
    have h0 : ⟪n w,x j⟫ = b w := (mem_walls _ _).mp h
    by_cases hj : j = i
    · subst j
      have h1 := congrArg (fun a => ⟪n w,a⟫) he'
      simp only [inner_add_right,real_inner_smul_right,h0] at h1
      have hh : ⟪n w,y⟫ = b w := by
        apply le_antisymm _ (hy w)
        apply (mul_le_mul_iff_right₀ hp).mp
        nlinarith [mul_le_mul_of_nonneg_left (hz w) hq.le,congrArg (fun a => a*b w) hs]
      simpa [u,B_apply] using hh
    simpa [u,B_apply,hj] using h0
  simpa [u] using congrFun hu.symm i

omit [FiniteDimensional ℝ E] in
/-- Corollary 2.2 on any open convex piece with fixed active sets.
Differentiability of the optimizer suffices. -/
theorem branch_shape {I : Set ℝ} (ho : IsOpen I) (hc : Convex ℝ I)
    {f : ℝ → V → E} (H : ∀ s ∈ I, LeftData T n b s)
    (hx : ∀ s ∈ I, Old T n b s (f s)) (hf : ∀ s ∈ I, DifferentiableAt ℝ f s)
    (ha : ∀ s ∈ I, ∀ t ∈ I,
      pairs (active (f s) n b (s^2)) = pairs (active (f t) n b (t^2)) ∧
      walls (active (f s) n b (s^2)) = walls (active (f t) n b (t^2))) :
    ((∀ s ∈ I, ∀ t ∈ I, f s = f t) ∧
      ∀ s ∈ I, ∀ i : V, f s i ∈ Set.extremePoints ℝ (container n b)) ∨
      (StrictAntiOn (best T n b) I ∧ StrictConvexOn ℝ I (best T n b)) := by
  by_cases he : ∀ s ∈ I, (pairs (active (f s) n b (s^2))).Nonempty
  · right
    have hcont : ContinuousOn (best T n b) I := by
      intro s hs
      have h : ContinuousAt (score T ∘ f) s := by
        have d : HasFDerivAt (shift T (f s)) (gradient T (f s)) (f s - f s) := by
          rw [sub_self]
          exact Distance.derivative ((H s hs).sep (hx s hs))
        have hd := d.comp_hasDerivAt s ((hf s hs).hasDerivAt.sub_const (f s))
        simpa only [Function.comp_def,shift,add_comm (f s),sub_add_cancel] using hd.continuousAt
      exact h.continuousWithinAt.congr (fun t ht => (hx t ht).2.symm) (hx s hs).2.symm
    have hsc := strict_chords hc hcont (fun s hs =>
      no_upper_line (H s hs) (hx s hs) (he s hs) (hf s hs)
        (Filter.eventually_of_mem (ho.mem_nhds hs) hx))
    refine ⟨?_,hsc⟩
    intro s hs t ht hst
    obtain ⟨u,hu,hv⟩ := exists_between hst
    have h := (strictConvexOn_iff_slope_strict_mono_adjacent.mp hsc).2 hs ht hu hv
    have h₁ : best T n b u ≤ best T n b s := (hx u (hc.ordConnected.out hs ht
      ⟨hu.le,hv.le⟩)).2.ge.trans ((H s hs).max (nested (H s hs).pos.le hu.le
        (hx u (hc.ordConnected.out hs ht ⟨hu.le,hv.le⟩)).1))
    have h₂ : best T n b t ≤ best T n b u := (hx t ht).2.ge.trans
      ((H s hs).max (nested ((H s hs).pos.trans hu).le hv.le (hx t ht).1))
    refine lt_of_le_of_ne (h₂.trans h₁) fun hh => ?_
    rw [hh,le_antisymm h₁ (hh.ge.trans h₂),sub_self,zero_div,zero_div] at h
    exact lt_irrefl _ h
  left
  push Not at he
  obtain ⟨r,hr,he⟩ := he
  have hn (s) (hs : s ∈ I) : ¬ (pairs (active (f s) n b (s^2))).Nonempty := by
    rwa [(ha s hs r hr).1]
  refine ⟨?_,fun s hs => vertex_of_slack (H s hs) (hx s hs) (hn s hs)⟩
  intro s hs t ht
  apply wall_unique (H s hs) (hx s hs) (hn s hs)
  rw [(ha s hs t ht).2]
  exact fun w h => (mem_walls _ _).mp h

end Separation.Geometry
