import Separation.Value

/-! # Tangent comparison and strict curvature on a smooth active branch -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}


def Advance (n : F → E) (b : F → ℝ) (s : ℝ) (x v : V → E) :=
  (∀ i ∈ pairs (active x n b (s^2)), 2*s ≤ A x i v) ∧
  ∀ j ∈ walls (active x n b (s^2)), 0 ≤ B n j v

omit [FiniteDimensional ℝ E] in
lemma advance_ray {v : V → E} (hs : 0 < s) (hx : x ∈ levelAt n b s) (hv : Advance n b s x v) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, x + h • v ∈ levelAt n b (s+h) := by
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have hy : Tendsto (fun h : ℝ => x + h • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (ht.smul (tendsto_const_nhds (x := v))).const_add x
  refine Eventually.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
    (eventually_all.mpr fun i => eventually_all.mpr fun f => ?_)
  · by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    by_cases he : ‖x i-x j‖^2 = s^2
    · have ha := hv.1 (i,j) ((mem_pairs _ _).mpr ⟨hij,he⟩)
      rw [A_apply] at ha
      have hnorm : ‖x i-x j‖ = s := by nlinarith [norm_nonneg (x i-x j)]
      have h1 : s ≤ ⟪x i-x j,v i-v j⟫ := by simpa using (show s ≤
        ⟪x (i,j).1 - x (i,j).2,v (i,j).1 - v (i,j).2⟫ by linarith)
      filter_upwards [hp] with h hh _
      simp only [Pi.add_apply,Pi.smul_apply,add_sub_add_comm,← smul_sub,add_zero]
      apply pow_le_pow_left₀ (add_nonneg hs.le hh.le)
      apply (mul_le_mul_iff_right₀ hs).mp
      have hb := real_inner_le_norm (x i-x j) ((x i-x j) + h • (v i-v j))
      rw [inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right,hnorm] at hb
      nlinarith
    have hl : s^2+0 < ‖x i-x j‖^2 := lt_of_le_of_ne (hx.1 i j hij) (by simpa using Ne.symm he)
    have ht' : Tendsto (fun h : ℝ => (s+h)^2+0) (𝓝[>] 0) (𝓝 (s^2+0)) := by
      simpa using ((ht.const_add s).pow 2).add_const 0
    exact (ht'.eventually_lt (((tendsto_pi_nhds.mp hy i).sub
      (tendsto_pi_nhds.mp hy j)).norm.pow 2) hl).mono fun _ h _ => h.le
  by_cases he : ⟪n f,x i⟫ = b f
  · have ha : 0 ≤ ⟪n f,v i⟫ := hv.2 (i,f) ((mem_walls _ _).mpr he)
    filter_upwards [hp] with h hh
    simp only [Pi.add_apply,Pi.smul_apply,inner_add_right,he,real_inner_smul_right]
    exact le_add_of_nonneg_right (mul_nonneg hh.le ha)
  exact ((tendsto_const_nhds.inner (tendsto_pi_nhds.mp hy i)).eventually_const_lt
    (lt_of_le_of_ne (hx.2 i f) (Ne.symm he))).mono fun _ h => h.le


omit [FiniteDimensional ℝ E] in
lemma advance_negative (H : LeftData T n b s) (hx : Old T n b s x)
    {v : V → E} (hv : Advance n b s x v) (he : (pairs (active x n b (s^2))).Nonempty) :
    gradient T x v < 0 := by
  apply H.negative hx v ⟨fun e h => (by linarith [H.pos] : 0 ≤ 2*s).trans (hv.1 e h),hv.2⟩
  intro h
  obtain ⟨e,hem⟩ := he
  have hn := hv.1 e hem
  rw [h,map_zero] at hn
  linarith [H.pos]

omit [FiniteDimensional ℝ E] in
theorem advance_curvature (H : LeftData T n b s) (hx : Old T n b s x)
    {v : V → E} (hv : Advance n b s x v) (he : (pairs (active x n b (s^2))).Nonempty) :
    0 < curvature T x v := by
  by_contra! hle
  have hs := H.sep hx
  have hn (e) (he : e ∈ T) : D e x ≠ 0 := sub_ne_zero.mpr (hs e he)
  have nonneg (e) (he : e ∈ T) : 0 ≤ transverseSq (D e x) (D e v) / (2*‖D e x‖) := by
    rw [transverseSq_eq (hn e he)]
    positivity
  have hz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp
    (le_antisymm hle (Finset.sum_nonneg nonneg))
  have hall : ∀ i j, ∃ r : ℝ, v i - v j = r • (x i - x j) := by
    apply Parallel.of_orientations H.list.covers
    intro e he
    have h := hz e he
    rw [transverseSq_eq (hn e he),div_eq_zero_iff] at h
    have hp : 0 < 2 * ‖D e x‖ := mul_pos (by norm_num) (norm_pos_iff.mpr (hn e he))
    exact ⟨_,sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h.resolve_right hp.ne')))⟩
  have hom : ∃ r : ℝ, ∀ i j, v i-v j = r • (x i-x j) := by
    by_cases h : ∃ a b : V, ∀ i, i = a ∨ i = b
    · obtain ⟨a,b,h⟩ := h
      exact Parallel.two_labels h hall
    exact Parallel.homothety (noncollinear_of_max hx.1 H.wide hs H.list.existsPair H.list.covers
      (H.localMax hx) h) hall
  obtain ⟨r,hr⟩ := hom
  have hg := advance_negative H hx hv he
  rw [gradient_homothety hs hr] at hg
  have hn := neg_of_mul_neg_left hg (score_pos hs H.list.existsPair).le
  obtain ⟨e,hem⟩ := he
  have hl := hv.1 e hem
  rw [A_apply,hr,real_inner_smul_right,real_inner_self_eq_norm_sq] at hl
  linarith [H.pos,mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg ‖x e.1 - x e.2‖)]

omit [FiniteDimensional ℝ E] in
lemma relaxed_advance {v : V → E} {h : ℝ} (hp : 0 < h) (hy : x + h • v ∈ levelAt n b (s+h)) :
    (∀ i ∈ pairs (active x n b (s^2)), 2*s ≤ A x i v + h * ‖D i v‖^2) ∧
    ∀ j ∈ walls (active x n b (s^2)), 0 ≤ B n j v := by
  have hf := active_of_real x n b (s^2) (z := h • v) (h := (s+h)^2-s^2) (by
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

omit [FiniteDimensional ℝ E] in
theorem advance_limit {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    {f : ℝ → V → E} {v : V → E} (hf : Tendsto f l (𝓝 v))
    (hy : ∀ᶠ h in l, x + h • f h ∈ levelAt n b (s+h)) :
    Advance n b s x v := by
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have ht : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  have he := (hp.and hy).mono fun _ h => relaxed_advance h.1 h.2
  constructor
  · intro i hi
    have hlim := ((A x i).continuous.continuousAt.tendsto.comp hf).add
      (ht.mul (((D i).continuous.continuousAt.tendsto.comp hf).norm.pow 2))
    rw [zero_mul,add_zero] at hlim
    exact ge_of_tendsto hlim (he.mono fun _ h => h.1 i hi)
  intro j hj
  exact ge_of_tendsto ((B n j).continuous.continuousAt.tendsto.comp hf)
    (he.mono fun _ h => h.2 j hj)

omit [Fintype F] [FiniteDimensional ℝ E] in
lemma along_advance (H : LeftData T n b s) (hx : Old T n b s x)
    {l : Filter ℝ} (hl : l ≤ 𝓝[>] 0)
    {f : ℝ → V → E} {v : V → E} (hf : Tendsto f l (𝓝 v))
    (hy : ∀ᶠ h in l, Old T n b (s+h) (x + h • f h)) :
    Tendsto (fun h => (best T n b (s+h)-best T n b s) / h) l (𝓝 (gradient T x v)) := by
  have ht : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have h1 := (loss_limit (Distance.derivative (H.sep hx)) ht hp hf).neg
  rw [neg_neg] at h1
  refine h1.congr' ?_
  filter_upwards [hy] with h he
  rw [shift_zero,hx.2,shift,he.2,← neg_div,neg_sub]

omit [FiniteDimensional ℝ E] in
/-- A differentiable selection is supplied by its converging difference quotients.
No fixed-active-set assumption is needed. With the convention
F(s+h) = F(s) + h a + h² q + o(h²), the lower bound is for q. -/
theorem branch_curvature (H : LeftData T n b s) (hx : Old T n b s x)
    (he : (pairs (active x n b (s^2))).Nonempty)
    {f : ℝ → V → E} {v : V → E} (hf : Tendsto f (𝓝[>] 0) (𝓝 v))
    (hy : ∀ᶠ h : ℝ in 𝓝[>] 0, Old T n b (s+h) (x+h • f h)) :
    Tendsto (fun h => (best T n b (s+h)-best T n b s) / h) (𝓝[>] 0) (𝓝 (gradient T x v)) ∧
    gradient T x v < 0 ∧ 0 < curvature T x v ∧
    ∀ q, Tendsto (fun h => (best T n b (s+h) - best T n b s - h * gradient T x v) / h^2)
      (𝓝[>] 0) (𝓝 q) → curvature T x v ≤ q := by
  have hv := advance_limit le_rfl hf (hy.mono fun _ h => h.1)
  refine ⟨along_advance H hx le_rfl hf hy,advance_negative H hx hv he,
    advance_curvature H hx hv he,fun q hq => ?_⟩
  have hs := second_variation (H.sep hx) le_rfl (tendsto_const_nhds (x := v))
  apply le_of_tendsto_of_tendsto hs hq
  filter_upwards [advance_ray H.pos hx.1 hv] with h hh
  rw [hx.2]
  exact div_le_div_of_nonneg_right
    (by linarith [H.max hh]) (sq_nonneg h)

end Separation.Geometry
