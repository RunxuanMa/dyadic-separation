import Separation.Collision

/-! # Unrestricted optima with coincident labels are sharp vertex multisets -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

open Finset
open scoped Classical
variable {v : V → E}
omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma zero_support (T : Finset (V × V)) (x v : V → E) {t : ℝ} (ht : 0 ≤ t) :
    score T x - t * zeroCost T x v ≤ score T (x + t • v) := by
  have h := Distance.support (split_sep T x) (t • v)
  rw [shift_zero,shift,map_smul,smul_eq_mul] at h
  rw [old_split T x,score_ray T x v ht,zeroCost]
  linarith

omit [FiniteDimensional ℝ E] in
private lemma independent_parallel (H : ZeroData T n b) (hx : Old T n b 0 x)
    (hv : WallDir n b x v) (hn : WallDir n b x (-v)) :
    ∀ e ∈ splitPairs T x, ∃ r : ℝ, v e.1 - v e.2 = r • (x e.1 - x e.2) := by
  have bound (v) (hv : WallDir n b x v) :
      ∃ t : ℝ, 0 < t ∧ score (splitPairs T x) (x + t • v) ≤ score (splitPairs T x) x := by
    obtain ⟨t,hp,hy⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (wall_ray hx.1 hv)).exists
    have he := (H.max hy).trans hx.2.ge
    rw [old_split T x,score_ray T x v hp.le] at he
    have hs : 0 ≤ score (tiedPairs T x) v := sum_nonneg fun _ _ => norm_nonneg _
    exact ⟨t,hp,by linarith [mul_nonneg hp.le hs]⟩
  obtain ⟨s,hs,hn'⟩ := bound _ hn
  have h1 := Distance.support (split_sep T x) (s • -v)
  rw [shift_zero,shift,map_smul,map_neg,smul_eq_mul] at h1
  have hg : 0 ≤ gradient (splitPairs T x) x v := by nlinarith
  obtain ⟨t,ht,hv'⟩ := bound _ hv
  have eq := Distance.support (split_sep T x) (t • v)
  have he := le_antisymm eq (by
    rw [shift_zero,shift,map_smul,smul_eq_mul]
    exact hv'.trans (le_add_of_nonneg_right (mul_nonneg ht.le hg)))
  intro e hh
  obtain ⟨r,hr⟩ := parallel_of_eq (split_sep T x) he e hh
  rw [Pi.smul_apply,Pi.smul_apply,← smul_sub] at hr
  exact ⟨t⁻¹*r,by rw [mul_smul,← hr,inv_smul_smul₀ ht.ne']⟩

omit [FiniteDimensional ℝ E] in
lemma zero_fixed (H : ZeroData T n b) (hx : Old T n b 0 x) (i : V) {e : E}
    (he : ∀ j, ⟪n j,x i⟫ = b j → ⟪n j,e⟫ = 0) : e = 0 := by
  by_contra hn
  let m : E → V → E := fun w j => if j = i then w else 0
  have wall (w) (hw : ∀ j, ⟪n j,x i⟫ = b j → 0 ≤ ⟪n j,w⟫) : WallDir n b x (m w) := by
    intro k j h
    by_cases hk : k = i
    · subst k;simpa [m] using hw j h
    simp [m,hk]
  have hm := independent_parallel H hx (wall e (fun j h => (he j h).ge)) (by
    have h : -m e = m (-e) := by funext j;by_cases hj : j = i <;> simp [m,hj]
    rw [h]
    exact wall _ fun j hj => by rw [inner_neg_right,he j hj,neg_zero])
  obtain ⟨y,hy,hoff⟩ := H.wide (x i) e hn
  let t := ⟪e,y-x i⟫ / ‖e‖^2
  let w := (y-x i)-t • e
  have hw : w ≠ 0 := fun h => hoff ⟨t,sub_eq_zero.mp h⟩
  have hp : ⟪e,w⟫ = 0 := by
    unfold w t
    rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)),sub_self]
  have hv : WallDir n b x (m w) := wall w (by
    intro j hj
    unfold w
    rw [inner_sub_right,real_inner_smul_right,he j hj,mul_zero,sub_zero,inner_sub_right,hj]
    exact sub_nonneg.mpr (hy j))
  have orth (j) (hj : i ≠ j) : ⟪x i-x j,w⟫ = 0 := by
    by_cases h : x i = x j
    · simp [h]
    have par : ∃ r : ℝ, e = r • (x i-x j) := by
      rcases H.list.covers i j hj with h1|h1
      · obtain ⟨r,hr⟩ := hm (i,j) (mem_filter.mpr ⟨h1,h⟩)
        exact ⟨r,by simpa [m,Ne.symm hj] using hr⟩
      obtain ⟨r,hr⟩ := hm (j,i) (mem_filter.mpr ⟨h1,Ne.symm h⟩)
      exact ⟨r,by simpa [m,Ne.symm hj,← smul_neg,neg_sub] using congrArg Neg.neg hr⟩
    obtain ⟨r,hr⟩ := par
    rw [hr,real_inner_smul_left] at hp
    exact (mul_eq_zero.mp hp).resolve_left (fun hz => hn (by rw [hr,hz,zero_smul]))
  obtain ⟨a,ha,hfe⟩ := ((show ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a from self_mem_nhdsWithin).and
    (wall_ray hx.1 hv)).exists
  apply ((H.max hfe).trans hx.2.ge).not_gt
  apply Distance.score_grows H.list.covers
  · intro j k
    rw [Pi.smul_apply,Pi.smul_apply,← smul_sub,real_inner_smul_right]
    by_cases h : j = i
    · subst j
      by_cases hki : k = i
      · simp [hki]
      simp [m,hki,orth k (Ne.symm hki)]
    by_cases hk : k = i
    · subst k
      rw [show m w j = 0 from if_neg h,show m w i = w from if_pos rfl,zero_sub,
        inner_neg_right,← inner_neg_left,neg_sub,orth j (Ne.symm h),mul_zero]
    simp [m,h,hk]
  obtain ⟨p,hp⟩ := H.list.existsPair
  obtain ⟨j,hj⟩ : ∃ j, j ≠ i := by
    by_cases hi : p.1 = i
    · exact ⟨p.2,fun h => H.list.proper p hp (hi.trans h.symm)⟩
    exact ⟨p.1,hi⟩
  refine ⟨i,j,?_⟩
  simpa [m,hj] using smul_ne_zero ha.ne' hw

omit [FiniteDimensional ℝ E] in
theorem zero_vertex (H : ZeroData T n b) (hx : Old T n b 0 x) (i : V) :
    x i ∈ Set.extremePoints ℝ (container n b) := by
  refine mem_extremePoints_iff_left.mpr ⟨hx.1.2 i,?_⟩
  rintro y hy z hz ⟨p,q,hp,hq,hs,he⟩
  apply sub_eq_zero.mp
  apply zero_fixed H hx i
  intro j hj
  have h : p * ⟪n j,y⟫ + q * ⟪n j,z⟫ = b j := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,he,hj]
  rw [inner_sub_right,hj]
  have h1 : b j ≤ ⟪n j,y⟫ := hy j
  have h2 : b j ≤ ⟪n j,z⟫ := hz j
  nlinarith [mul_le_mul_of_nonneg_left h2 hq.le,congrArg (· * b j) hs]

omit [FiniteDimensional ℝ E] in
theorem zero_strict (H : ZeroData T n b) (hx : Old T n b 0 x) (hv : WallDir n b x v)
    (hn : v ≠ 0) : 0 < zeroCost T x v := by
  by_contra! he
  have ht2 : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_mul 2,
      (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).mono fun t h => by
        change 0 < 2*t;positivity⟩
  obtain ⟨t,ht,hm,hm2⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
    ((wall_ray hx.1 hv).and (ht2.eventually (wall_ray hx.1 hv)))).exists
  have hy : Old T n b 0 (x+t • v) := ⟨hm,le_antisymm (H.max hm) (by
    have h := zero_support T x v ht.le
    rw [hx.2] at h
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le he])⟩
  apply hn
  funext i
  apply zero_fixed H hy i
  intro j hj
  rw [Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right] at hj
  rcases (hx.1.2 i j).eq_or_lt with h|h
  · exact (mul_eq_zero.mp (show t * ⟪n j,v i⟫ = 0 by linarith)).resolve_left ht.ne'
  have hm' := hm2.2 i j
  rw [Pi.add_apply,Pi.smul_apply,inner_add_right,real_inner_smul_right] at hm'
  linarith

end Separation.Geometry
