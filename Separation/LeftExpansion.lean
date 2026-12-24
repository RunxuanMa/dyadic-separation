import Separation.LeftCompact

/-! # The left envelope, first and second coefficients -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

variable {a : ℝ} {v : V → E} {f : ℝ → V → E} {l : Filter ℝ}

omit [FiniteDimensional ℝ E] in
lemma lower_linear (H : LeftData T n b s) (ha : a ∈ derivatives T n b s) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h*a ≤ gainLeft T n b s h := by
  obtain ⟨x,v,hx,hv,rfl⟩ := ha
  filter_upwards [left_ray H.pos hx.1 hv] with h hh
  have hs := Distance.support (H.sep hx) (h • v)
  rw [shift_zero,map_smul,smul_eq_mul,hx.2,shift] at hs
  unfold gainLeft
  linarith [H.max hh]

omit [Fintype F] [FiniteDimensional ℝ E] in
lemma slope_left (H : LeftData T n b s) (hl : l ≤ 𝓝[>] 0)
    (hx : Old T n b s x) (hf : Tendsto f l (𝓝 v))
    (hy : ∀ᶠ h in l, Old T n b (s-h) (x + h • f h)) :
    Tendsto (fun h => gainLeft T n b s h / h) l (𝓝 (gradient T x v)) := by
  have ht : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have h1 := (loss_limit (Distance.derivative (H.sep hx)) ht hp hf).neg
  rw [neg_neg] at h1
  refine h1.congr' ?_
  filter_upwards [hy] with h he
  rw [shift_zero,hx.2,shift,he.2,← neg_div,neg_sub,gainLeft]

omit [FiniteDimensional ℝ E] in
lemma max_slope (H : LeftData T n b s) [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    (hx : Old T n b s x) (hv : Motion n b s x v) (hf : Tendsto f l (𝓝 v))
    (hy : ∀ᶠ h in l, Old T n b (s-h) (x + h • f h)) :
    IsGreatest (derivatives T n b s) (gradient T x v) := by
  refine ⟨⟨x,v,hx,hv,rfl⟩,?_⟩
  intro a ha
  apply ge_of_tendsto (slope_left H hl hx hf hy)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  filter_upwards [hp,(lower_linear H ha).filter_mono hl] with h hh h1
  rwa [le_div_iff₀ hh,mul_comm]

/-- The actual left derivative is attained by a linearized motion.
The error is nonnegative and bounded above by a constant times h². -/
theorem left_first (H : LeftData T n b s) :
    ∃ a, IsGreatest (derivatives T n b s) a ∧ 0 ≤ a ∧
      ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ gainLeft T n b s h - h*a ∧
        gainLeft T n b s h - h*a ≤ C*h^2 := by
  obtain ⟨x,v,f,hx,hv,hf,hy⟩ := left_compact H _ (Ultrafilter.of_le _)
  let a := gradient T x v
  have ha := max_slope H (Ultrafilter.of_le _) hx hv hf (hy.mono fun _ h => h.1)
  have h0 : (0:ℝ) ∈ derivatives T n b s := by
    refine ⟨x,0,hx,?_,map_zero _⟩
    have hs := H.pos
    exact ⟨fun i _ => by rw [map_zero];linarith,fun j _ => by rw [map_zero]⟩
  refine ⟨a,ha,ha.2 h0,?_⟩
  apply uniform_eventual (fun _ _ h _ hh => ⟨hh.1,hh.2.trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩)
  intro u hl
  obtain ⟨z,w,g,hz,_,hg,he⟩ := left_compact H u hl
  obtain ⟨M,hm⟩ := gradient_cap H ha hz hl hg (he.mono fun _ h => h.1.1)
  have ht := second_variation (H.sep hz) hl hg
  have hp : ∀ᶠ h : ℝ in (u : Filter ℝ), 0 < h := hl self_mem_nhdsWithin
  refine ⟨curvature T z w + 1 + M*a,?_⟩
  filter_upwards [hp,he,hm,(lower_linear H ha.1).filter_mono hl,ht.eventually_lt_const
    (lt_add_one _)] with h hh h1 h2 h3 h4
  rw [div_lt_iff₀ (sq_pos_of_pos hh),h1.1.2,hz.2] at h4
  exact ⟨sub_nonneg.mpr h3,by
    unfold gainLeft
    change gradient T z (g h) ≤ (1+M*h)*a at h2
    linarith only [h4,mul_le_mul_of_nonneg_left h2 hh.le]⟩

omit [FiniteDimensional ℝ E] in
lemma lower_quadratic (H : LeftData T n b s) (hl : l ≤ 𝓝[>] 0)
    (ha : a ∈ curvatures T n b s) :
    ∃ r, Tendsto r l (𝓝 a) ∧ ∀ᶠ h in l, r h ≤ gainLeft T n b s h / h^2 := by
  obtain ⟨x,v,hx,hv,hg,rfl⟩ := ha
  refine ⟨_,second_variation (H.sep hx) hl (tendsto_const_nhds (x := v)),?_⟩
  filter_upwards [(left_ray H.pos hx.1 hv).filter_mono hl] with h hh
  rw [hg,mul_zero,sub_zero,hx.2]
  exact div_le_div_of_nonneg_right (sub_le_sub (H.max hh) le_rfl) (sq_nonneg _)

private lemma second_along (H : LeftData T n b s) (ha : IsGreatest (derivatives T n b s) 0)
    (u : Ultrafilter ℝ) (hl : (u : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ q, IsGreatest (curvatures T n b s) q ∧
      Tendsto (fun h => gainLeft T n b s h / h^2) (u : Filter ℝ) (𝓝 q) := by
  obtain ⟨x,v,f,hx,hv,hf,hy⟩ := left_compact H u hl
  obtain ⟨M,hm⟩ := gradient_cap H ha hx hl hf (hy.mono fun _ h => h.1.1)
  have he := (max_slope H hl hx hv hf (hy.mono fun _ h => h.1)).unique ha
  have hq : curvature T x v ∈ curvatures T n b s := ⟨x,v,hx,hv,he,rfl⟩
  obtain ⟨r,hr,hlo⟩ := lower_quadratic H hl hq
  have hlim : Tendsto (fun h => gainLeft T n b s h / h^2) (u : Filter ℝ) (𝓝 (curvature T x v)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hr (second_variation (H.sep hx) hl hf) hlo
    have hp : ∀ᶠ h : ℝ in (u : Filter ℝ), 0 < h := hl self_mem_nhdsWithin
    filter_upwards [hp,hm,hy] with h hh h1 h2
    rw [mul_zero] at h1
    rw [h2.1.2,hx.2,gainLeft]
    exact div_le_div_of_nonneg_right (by
      linarith only [mul_nonpos_of_nonneg_of_nonpos hh.le h1]) (sq_nonneg _)
  refine ⟨_,⟨hq,?_⟩,hlim⟩
  intro a ha'
  obtain ⟨u,hu,hle⟩ := lower_quadratic H hl ha'
  exact le_of_tendsto_of_tendsto hu hlim hle

/-- When the slope vanishes the maximum of the transverse quadratic form
on the zero-slope face is the second coefficient. -/
theorem left_second (H : LeftData T n b s) (ha : IsGreatest (derivatives T n b s) 0) :
    ∃ q, IsGreatest (curvatures T n b s) q ∧ 0 ≤ q ∧
      Tendsto (fun h => gainLeft T n b s h / h^2) (𝓝[>] 0) (𝓝 q) := by
  obtain ⟨q,hq,_⟩ := second_along H ha _ (Ultrafilter.of_le _)
  have hlim : Tendsto (fun h => gainLeft T n b s h / h^2) (𝓝[>] 0) (𝓝 q) := by
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    obtain ⟨a,he,hl⟩ := second_along H ha u hu
    rwa [hq.unique he]
  refine ⟨q,hq,ge_of_tendsto hlim ?_,hlim⟩
  filter_upwards [lower_linear H ha.1] with h hh
  rw [mul_zero] at hh
  exact div_nonneg hh (sq_nonneg h)

end Separation.Geometry
