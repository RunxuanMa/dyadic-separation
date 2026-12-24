import Separation.LeftModel

/-! # Compactness at the linear displacement scale on the left -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

private lemma displacement (H : LeftData T n b s) (hx : Old T n b s x)
    {l : Filter ℝ} (hl : l ≤ 𝓝[>] 0) {z : ℝ → V → E} (hz : Tendsto z l (𝓝 0))
    (hy : ∀ᶠ h in l, x + z h ∈ levelAt n b (s-h) ∧ score T x ≤ score T (x + z h)) :
    ∃ M : ℝ, ∀ᶠ h in l, ‖z h‖ ≤ M*h := by
  obtain ⟨C,hC,hb⟩ := augmented_bound (H.negative hx)
  let r := (1/2:ℝ)/C
  have hr : 0 < r := by unfold r; positivity
  have hcr : C*r = 1/2 := mul_div_cancel₀ _ hC.ne'
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have ht := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (Distance.derivative (H.sep hx))).def hr
  refine ⟨4*C*s,?_⟩
  filter_upwards [hp,hy,hz.eventually ht,hz.norm.eventually_lt_const
    (show ‖(0:V → E)‖ < r/4 by rw [norm_zero];positivity)] with h hh he h1 h2
  have hf := active_of_real x n b (s^2) (z := z h) (h := (s-h)^2-s^2) (by
    refine ⟨fun i j hij => ?_,he.1.2⟩
    linarith [he.1.1 i j hij])
  have ps := H.pos
  have h3 : ∀ e ∈ pairs (active x n b (s^2)), -(2*s*h+r*‖z h‖) ≤ A x e (z h) := by
    intro e hem
    have h4 : ‖D e (z h)‖ ≤ 2 * ‖z h‖ := by
      rw [D_apply,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm _ _) (norm_le_pi_norm _ _))
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    nlinarith [hf.1 e hem,mul_le_mul_of_nonneg_right h2.le (norm_nonneg (z h))]
  simp only [zero_add,shift,add_zero,Real.norm_eq_abs] at h1
  have h6 : -(2*s*h+r*‖z h‖) ≤ gradient T x (z h) := by
    nlinarith [he.2,(abs_le.mp h1).2]
  have h7 := hb (z h) _ (by positivity) h3 hf.2 h6
  linarith only [h7,congrArg (· * ‖z h‖) hcr]

omit [FiniteDimensional ℝ E] in
lemma relaxed {v : V → E} {h : ℝ} (hp : 0 < h) (hy : x + h • v ∈ levelAt n b (s-h)) :
    (∀ i ∈ pairs (active x n b (s^2)), -2*s ≤ A x i v + h * ‖D i v‖^2) ∧
    ∀ j ∈ walls (active x n b (s^2)), 0 ≤ B n j v := by
  have hf := active_of_real x n b (s^2) (z := h • v) (h := (s-h)^2-s^2) (by
    refine ⟨fun i j hij => ?_,hy.2⟩;linarith [hy.1 i j hij])
  constructor
  · intro i hi
    have he := hf.1 i hi
    rw [map_smul,smul_eq_mul,map_smul,norm_smul,Real.norm_of_nonneg hp.le] at he
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith
  intro j hj
  have he := hf.2 j hj
  rw [map_smul,smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_right he hp

/-- Every ultrafilter of left increments admits an optimal velocity with
a finite limit. No assumption about a continuous optimizer selection. -/
lemma left_compact (H : LeftData T n b s) (u : Ultrafilter ℝ) (hl : (u : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ x v f, Old T n b s x ∧ Motion n b s x v ∧ Tendsto f (u : Filter ℝ) (𝓝 v) ∧
      ∀ᶠ h in (u : Filter ℝ), Old T n b (s-h) (x + h • f h) ∧
        score T x ≤ score T (x + h • f h) := by
  let l := (u : Filter ℝ)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have ht : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  obtain ⟨y,hy⟩ := selectEventually (H.value.filter_mono hl)
  obtain ⟨x,hx,hyx⟩ := compactLimit H.compact (y := y)
    (hy.mono fun _ h => level_subset_zero _ h.1.1)
  have ht' : Tendsto (fun h : ℝ => (s-h)^2+0) l (𝓝 (s^2+0)) := by
    simpa using ((ht.const_sub s).pow 2).add_const 0
  have hx' : x ∈ levelAt n b s := by
    refine ⟨fun i j hij => ?_,hx.2⟩
    exact le_of_tendsto_of_tendsto ht' (((tendsto_pi_nhds.mp hyx i).sub
      (tendsto_pi_nhds.mp hyx j)).norm.pow 2) (hy.mono fun _ h => h.1.1.1 i j hij)
  have ho : Old T n b s x := ⟨hx',le_antisymm (H.max hx') (ge_of_tendsto
    ((score_continuous T).continuousAt.tendsto.comp hyx) (hy.mono fun _ h => h.2))⟩
  let z := fun h => y h - x
  let f := fun h : ℝ => h⁻¹ • z h
  have hz : Tendsto z l (𝓝 0) := by simpa [z] using hyx.sub_const x
  obtain ⟨M,hM⟩ := displacement H ho hl hz (hy.mono fun h he => by
    rw [show x+z h = y h by simp [z],ho.2];exact ⟨he.1.1,he.2⟩)
  have hb : ∀ᶠ h in l, ‖f h‖ ≤ M := by
    filter_upwards [hp,hM] with h hh hm
    have he : h * ‖f h‖ = ‖z h‖ := by
      simpa only [norm_smul,Real.norm_of_nonneg hh.le] using
        congrArg norm (show h • f h = z h from smul_inv_smul₀ hh.ne' _)
    rw [← mul_le_mul_iff_right₀ hh,he,mul_comm h]
    exact hm
  obtain ⟨v,hv⟩ := ultraLimit (u := u) hb
  have he : ∀ᶠ h in l, Old T n b (s-h) (x + h • f h) ∧ score T x ≤ score T (x + h • f h) := by
    filter_upwards [hp,hy] with h hh h1
    rw [show h • f h = z h from smul_inv_smul₀ hh.ne' _,show x+z h = y h by simp [z],ho.2]
    exact h1
  refine ⟨x,v,f,ho,?_,hv,he⟩
  have hfe := (hp.and he).mono fun _ h => relaxed h.1 h.2.1.1
  constructor
  · intro i hi
    have hlim := ((A x i).continuous.continuousAt.tendsto.comp hv).add
      (ht.mul (((D i).continuous.continuousAt.tendsto.comp hv).norm.pow 2))
    rw [zero_mul,add_zero] at hlim
    rw [← neg_mul]
    exact ge_of_tendsto hlim (hfe.mono fun _ h => h.1 i hi)
  intro j hj
  exact ge_of_tendsto ((B n j).continuous.continuousAt.tendsto.comp hv)
    (hfe.mono fun _ h => h.2 j hj)

omit [FiniteDimensional ℝ E] in
lemma gradient_cap (H : LeftData T n b s) {a : ℝ} (ha : IsGreatest (derivatives T n b s) a)
    (hx : Old T n b s x) {f : ℝ → V → E} {v : V → E}
    {l : Filter ℝ} (hl : l ≤ 𝓝[>] 0) (hf : Tendsto f l (𝓝 v))
    (hy : ∀ᶠ h in l, x + h • f h ∈ levelAt n b (s-h)) :
    ∃ M : ℝ, ∀ᶠ h in l, gradient T x (f h) ≤ (1+M*h)*a := by
  let M := ((2*(‖v‖+1))^2)/(2*s)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have ps := H.pos
  have hm : 0 ≤ M := by unfold M;positivity
  refine ⟨M,?_⟩
  filter_upwards [hp,hy,hf.norm.eventually_lt_const (lt_add_one _)] with h hh he hb
  have h0 : 0 < 1+M*h := by positivity
  obtain ⟨h1,h2⟩ := relaxed hh he
  have h3 : Motion n b s x ((1+M*h)⁻¹ • f h) := by
    constructor
    · intro i hi
      rw [map_smul,smul_eq_mul,le_inv_mul_iff₀ h0]
      have hd : ‖D i (f h)‖ ≤ 2*(‖v‖+1) := by
        rw [D_apply,two_mul]
        exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ _).trans hb.le)
          ((norm_le_pi_norm _ _).trans hb.le))
      have h4 : ‖D i (f h)‖^2 ≤ M*(2*s) := by
        rw [show M*(2*s) = _ from div_mul_cancel₀ _ (by positivity : 2*s ≠ 0)]
        exact pow_le_pow_left₀ (norm_nonneg _) hd 2
      linarith only [h1 i hi,mul_le_mul_of_nonneg_left h4 hh.le]
    intro j hj
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (by positivity) (h2 j hj)
  have he' := ha.2 ⟨x,_,hx,h3,rfl⟩
  rw [map_smul,smul_eq_mul,inv_mul_le_iff₀ h0] at he'
  exact he'

end Separation.Geometry
