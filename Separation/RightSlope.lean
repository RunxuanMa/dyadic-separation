import Separation.Curvature

/-! # Finite right derivatives and the linear program of forward motions -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}



def rightSlopes (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) :=
  {a | ∃ x v, Old T n b s x ∧ Advance n b s x v ∧ gradient T x v = a}

variable {a : ℝ}

omit [FiniteDimensional ℝ E] in
lemma lower_right (H : LeftData T n b s) (ha : a ∈ rightSlopes T n b s) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, h*a ≤ best T n b (s+h) - best T n b s := by
  obtain ⟨x,v,hx,hv,rfl⟩ := ha
  filter_upwards [advance_ray H.pos hx.1 hv] with h hh
  have hs := Distance.support (H.sep hx) (h • v)
  rw [shift_zero,map_smul,smul_eq_mul,hx.2,shift] at hs
  linarith [H.max hh]

theorem finite_right_slope (H : LeftData T n b s)
    (hr : ∃ r, s < r ∧ (levelAt (V := V) n b r).Nonempty)
    (ha : Tendsto (fun h => (best T n b (s+h) - best T n b s) / h) (𝓝[>] 0) (𝓝 a)) :
    IsGreatest (rightSlopes T n b s) a := by
  constructor
  case right =>
    intro c hc
    apply ge_of_tendsto ha
    filter_upwards [self_mem_nhdsWithin,lower_right H hc] with h hh hl
    rw [le_div_iff₀ (show 0 < h from hh),mul_comm]
    exact hl
  let u := Ultrafilter.of (𝓝[>] (0:ℝ))
  let l := (u : Filter ℝ)
  have hl : l ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have ht : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  obtain ⟨r,hr,hne⟩ := hr
  have hy : ∀ᶠ h : ℝ in l, ∃ y, Old T n b (s+h) y ∧ y ∈ levelAt n b s := by
    filter_upwards [hp,ht.eventually_lt_const (sub_pos.mpr hr)] with h hh hr'
    have h1 : s ≤ s+h := by linarith
    obtain ⟨y,hy,he⟩ := (attained T (H.compact.of_isClosed_subset
      (isClosed_level n b ((s+h)^2) 0) (level_subset_zero (s+h)))
      (hne.mono (nested (H.pos.le.trans h1) (by linarith)))).1
    exact ⟨y,⟨hy,he⟩,nested H.pos.le h1 hy⟩
  obtain ⟨y,hy⟩ := selectEventually hy
  obtain ⟨x,hx,hyx⟩ := compactLimit (u := u) (H.compact.of_isClosed_subset
    (isClosed_level n b (s^2) 0) (level_subset_zero s)) (y := y) (hy.mono fun _ h => h.2)
  have hs := (((ha.mono_left hl).mul ht).add_const (best T n b s))
  rw [mul_zero,zero_add] at hs
  have ho : Old T n b s x := by
    refine ⟨hx,tendsto_nhds_unique ((score_continuous T).continuousAt.tendsto.comp hyx) (hs.congr' ?_)⟩
    filter_upwards [hp,hy] with h hh he
    rw [div_mul_cancel₀ _ hh.ne',sub_add_cancel,Function.comp_apply,he.1.2]
  obtain ⟨c,hc,δ,hδ,he⟩ := sharpness_of_max (T := T) (P := x) (s := s^2) hx H.wide
    (H.sep ho) H.list.existsPair H.list.covers
    ⟨1,one_pos,fun z _ hfe => (H.max (r := s) hfe).trans ho.2.ge⟩
  let f := fun h : ℝ => h⁻¹ • (y h - x)
  have hy' (h : ℝ) (hh : 0 < h) : x + h • f h = y h := by
    rw [show h • f h = y h-x from smul_inv_smul₀ hh.ne' _,add_sub_cancel]
  have hz : Tendsto (fun h => y h - x) l (𝓝 0) := by simpa using hyx.sub_const x
  have hb : ∀ᶠ h in l, ‖f h‖ ≤ (1-a)/c := by
    filter_upwards [hp,hy,hz.norm.eventually_lt_const (by simpa using hδ : ‖(0:V → E)‖ < δ),
      (ha.mono_left hl).eventually_const_lt (sub_one_lt a)] with h hh h1 h2 h3
    have hu := he _ h2 (by rw [add_sub_cancel]; exact h1.2)
    rw [ho.2,add_sub_cancel,h1.1.2] at hu
    rw [lt_div_iff₀ hh] at h3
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
  exact ⟨x,v,ho,advance_limit hl hv (hu.mono fun _ h => h.1),
    tendsto_nhds_unique (along_advance H ho hl hv hu) (ha.mono_left hl)⟩

end Separation.Geometry
