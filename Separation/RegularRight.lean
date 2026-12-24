import Separation.RightSlope

/-! # A single forward witness implies an attained right slope with quadratic error -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}




lemma compact_advance (H : LeftData T n b s) {a : ℝ} (ha : a ∈ rightSlopes T n b s)
    (u : Ultrafilter ℝ) (hl : (u : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ x v f, Old T n b s x ∧ Advance n b s x v ∧ Tendsto f (u : Filter ℝ) (𝓝 v) ∧
      ∀ᶠ h in (u : Filter ℝ), Old T n b (s+h) (x + h • f h) := by
  let l := (u : Filter ℝ)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have ht : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  have hlo := (lower_right H ha).filter_mono hl
  obtain ⟨z,w,hz,hw,_⟩ := ha
  have hy : ∀ᶠ h : ℝ in l, ∃ y, Old T n b (s+h) y ∧ y ∈ levelAt n b s := by
    filter_upwards [hp,(advance_ray H.pos hz.1 hw).filter_mono hl] with h hh hf
    obtain ⟨y,hy,he⟩ := (attained T (H.compact.of_isClosed_subset
      (isClosed_level n b ((s+h)^2) 0) (level_subset_zero (s+h))) ⟨_,hf⟩).1
    exact ⟨y,⟨hy,he⟩,nested H.pos.le (le_add_of_nonneg_right hh.le) hy⟩
  obtain ⟨y,hy⟩ := selectEventually hy
  obtain ⟨x,hx,hyx⟩ := compactLimit (u := u) (H.compact.of_isClosed_subset
    (isClosed_level n b (s^2) 0) (level_subset_zero s)) (y := y) (hy.mono fun _ h => h.2)
  have ho : Old T n b s x := by
    refine ⟨hx,le_antisymm (H.max hx) ?_⟩
    have ht' := (ht.mul_const a).add_const (best T n b s)
    rw [zero_mul,zero_add] at ht'
    apply le_of_tendsto_of_tendsto ht' ((score_continuous T).continuousAt.tendsto.comp hyx)
    filter_upwards [hlo,hy] with h h1 h2
    rw [Function.comp_apply,h2.1.2]
    exact le_sub_iff_add_le.mp h1
  obtain ⟨c,hc,δ,hδ,he⟩ := sharpness_of_max (T := T) (P := x) (s := s^2) hx H.wide
    (H.sep ho) H.list.existsPair H.list.covers
    ⟨1,one_pos,fun z _ hfe => (H.max (r := s) hfe).trans ho.2.ge⟩
  let f := fun h : ℝ => h⁻¹ • (y h - x)
  have hy' (h : ℝ) (hh : 0 < h) : x + h • f h = y h := by
    rw [show h • f h = y h-x from smul_inv_smul₀ hh.ne' _,add_sub_cancel]
  have hz : Tendsto (fun h => y h - x) l (𝓝 0) := by simpa using hyx.sub_const x
  have hb : ∀ᶠ h in l, ‖f h‖ ≤ (1-a)/c := by
    filter_upwards [hp,hy,hz.norm.eventually_lt_const (by simpa using hδ : ‖(0:V → E)‖ < δ),
      hlo] with h hh h1 h2 h3
    have hu := he _ h2 (by rw [add_sub_cancel]; exact h1.2)
    rw [ho.2,add_sub_cancel,h1.1.2] at hu
    rw [le_div_iff₀ hc]
    have hn : h * ‖f h‖ = ‖y h-x‖ := by
      simpa only [norm_smul,Real.norm_of_nonneg hh.le] using
        congrArg norm (show h • f h = y h-x from smul_inv_smul₀ hh.ne' _)
    apply (mul_le_mul_iff_right₀ hh).mp
    rw [← mul_assoc,hn]
    linarith
  obtain ⟨v,hv⟩ := ultraLimit (u := u) hb
  have hu : ∀ᶠ h in l, Old T n b (s+h) (x+h • f h) := by
    filter_upwards [hp,hy] with h hh h1
    rw [hy' h hh]
    exact h1.1
  exact ⟨x,v,f,ho,advance_limit hl hv (hu.mono fun _ h => h.1),hv,hu⟩

omit [FiniteDimensional ℝ E] in
lemma advance_cap (H : LeftData T n b s) {a : ℝ} (ha : IsGreatest (rightSlopes T n b s) a)
    (hx : Old T n b s x) {v : V → E} (hv : Advance n b s x v)
    {f : ℝ → V → E} {l : Filter ℝ} (hl : l ≤ 𝓝[>] 0) (hf : Tendsto f l (𝓝 v))
    (hy : ∀ᶠ h in l, Old T n b (s+h) (x + h • f h)) :
    ∃ C : ℝ, ∀ᶠ h in l, gradient T x (f h) ≤ a+C*h := by
  let M := 2*(‖v‖+1)
  let c := M^2/(2*s)
  have ps := H.pos
  have hc : 0 ≤ c := by unfold c;positivity
  have he : c*(2*s) = M^2 := div_mul_cancel₀ _ (by positivity)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  refine ⟨-(c*gradient T x v),?_⟩
  filter_upwards [hp,hy,hf.norm.eventually_lt_const (lt_add_one _)] with h hh h1 h2
  obtain ⟨hp',hw⟩ := relaxed_advance hh h1.1
  have hg : Advance n b s x (f h + (c*h) • v) := by
    constructor
    · intro e hem
      have h3 : ‖D e (f h)‖ ≤ M := by
        rw [D_apply]
        refine (norm_sub_le _ _).trans ?_
        unfold M
        linarith [norm_le_pi_norm (f h) e.1,norm_le_pi_norm (f h) e.2]
      rw [map_add,map_smul,smul_eq_mul]
      have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h3 2) hh.le
      rw [← he] at h4
      linarith only [h4,hp' e hem,mul_le_mul_of_nonneg_left (hv.1 e hem) (mul_nonneg hc hh.le)]
    intro j hj
    rw [map_add,map_smul,smul_eq_mul]
    exact add_nonneg (hw _ hj) (mul_nonneg (mul_nonneg hc hh.le) (hv.2 _ hj))
  have hm := ha.2 (show gradient T x (f h + (c*h) • v) ∈ rightSlopes T n b s from ⟨x,_,hx,hg,rfl⟩)
  rw [map_add,map_smul,smul_eq_mul] at hm
  linarith

theorem regular_right (H : LeftData T n b s) (hr : (rightSlopes T n b s).Nonempty) :
    ∃ a, IsGreatest (rightSlopes T n b s) a ∧
      ∃ C : ℝ, ∀ᶠ h : ℝ in 𝓝[>] 0, 0 ≤ best T n b (s+h) - best T n b s - h*a ∧
        best T n b (s+h) - best T n b s - h*a ≤ C*h^2 := by
  obtain ⟨b',hb⟩ := hr
  obtain ⟨x,v,f,hx,hv,hf,hy⟩ := compact_advance H hb _ (Ultrafilter.of_le _)
  let a := gradient T x v
  have ha : IsGreatest (rightSlopes T n b s) a := by
    refine ⟨⟨x,v,hx,hv,rfl⟩,?_⟩
    intro c hc
    apply ge_of_tendsto (along_advance H hx (Ultrafilter.of_le _) hf hy)
    have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    filter_upwards [(hp.and (lower_right H hc)).filter_mono (Ultrafilter.of_le _)] with h hh
    rw [le_div_iff₀ hh.1,mul_comm]
    exact hh.2
  refine ⟨a,ha,?_⟩
  apply uniform_eventual (fun _ _ h _ hh => ⟨hh.1,hh.2.trans
    (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩)
  intro u hl
  obtain ⟨z,w,g,hz,hw,hg,he⟩ := compact_advance H hb u hl
  obtain ⟨M,hm⟩ := advance_cap H ha hz hw hl hg he
  have ht := second_variation (H.sep hz) hl hg
  have hp : ∀ᶠ h : ℝ in (u : Filter ℝ), 0 < h := hl self_mem_nhdsWithin
  refine ⟨curvature T z w + 1 + M,?_⟩
  filter_upwards [hp,he,hm,(lower_right H ha.1).filter_mono hl,ht.eventually_lt_const
    (lt_add_one _)] with h hh h1 h2 h3 h4
  rw [div_lt_iff₀ (sq_pos_of_pos hh),h1.2,hz.2] at h4
  exact ⟨sub_nonneg.mpr h3,by linarith only [h4,mul_le_mul_of_nonneg_left h2 hh.le]⟩

end Separation.Geometry
