import Separation.Clusters

/-! # The closed feasibility interval and regularity of the maximum -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}


variable {r : ℝ}

omit [FiniteDimensional ℝ E] [Fintype F] [Fintype V] in
lemma nested (hr : 0 ≤ r) (hrs : r ≤ s) :
    levelAt (V := V) n b s ⊆ levelAt n b r :=
  fun _ h => ⟨fun i j hij => (add_le_add_right (pow_le_pow_left₀ hr hrs 2) 0).trans
    (h.1 i j hij), h.2⟩

omit [FiniteDimensional ℝ E] [Fintype F] [Fintype V] in
lemma ZeroData.antitone (H : ZeroData T n b) (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : (levelAt (V := V) n b s).Nonempty) : best T n b s ≤ best T n b r := by
  obtain ⟨x,hx,he⟩ := (attained T (H.compact.of_isClosed_subset
    (isClosed_level n b (s^2) 0) (level_subset_zero s)) hs).1
  exact he.ge.trans (H.max (nested hr hrs hx))

omit [FiniteDimensional ℝ E] [Fintype F] [Fintype V] in
theorem feasible_interval (H : ZeroData T n b) :
    ∃ R : ℝ, 0 < R ∧ (∀ t : ℝ, 0 ≤ t → ((levelAt (V := V) n b t).Nonempty ↔ t ≤ R)) ∧
      AntitoneOn (best T n b) (Icc 0 R) := by
  let δ (y : V → E) := T.inf' H.list.existsPair fun e => ‖y e.1 - y e.2‖
  have hd : Continuous δ := by
    have hc := Continuous.finset_inf' (f := fun e (y : V → E) => ‖y e.1 - y e.2‖)
      H.list.existsPair fun i _ => ((continuous_apply i.1).sub (continuous_apply i.2)).norm
    convert hc using 1
    funext y
    rw [Finset.inf'_apply]
  have bound (t : ℝ) (y : V → E) (hy : y ∈ levelAt n b t) : t ≤ δ y := by
    apply (Finset.le_inf'_iff _ _).mpr
    intro e he
    nlinarith [hy.1 _ _ (H.list.proper e he), norm_nonneg (y e.1 - y e.2)]
  obtain ⟨t,ht,y,hy⟩ := H.room
  obtain ⟨z,hz,hm⟩ := H.compact.exists_isMaxOn ⟨y,level_subset_zero t hy⟩ hd.continuousOn
  have hpos := ht.trans_le ((bound t y hy).trans (hm (level_subset_zero t hy)))
  have hR : z ∈ levelAt n b (δ z) := by
    refine ⟨fun i j hij => ?_,hz.2⟩
    rw [add_zero]
    apply pow_le_pow_left₀ hpos.le
    rcases H.list.covers i j hij with h|h
    · exact Finset.inf'_le _ h
    rw [norm_sub_rev]
    exact Finset.inf'_le _ h
  exact ⟨_,hpos,fun u hu => ⟨fun ⟨w,hw⟩ => (bound u w hw).trans (hm (level_subset_zero u hw)),
    fun h => ⟨z,nested hu h hR⟩⟩, fun _ ha _ hb hab =>
    H.antitone ha.1 hab ⟨z,nested hb.1 hb.2 hR⟩⟩

theorem left_slope (H : LeftData T n b s) {a : ℝ} (ha : IsGreatest (derivatives T n b s) a) :
    Tendsto (fun h => gainLeft T n b s h / h) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨c,hc,_,C,hC⟩ := left_first H
  obtain rfl := ha.unique hc
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun h => a+C*h) (𝓝[>] 0) (𝓝 a) := by
    simpa using (ht.const_mul C).const_add a
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [hC,hp] with h hh h0
    exact (le_div_iff₀ h0).mpr (by linarith [hh.1])
  filter_upwards [hC,hp] with h hh h0
  exact (div_le_iff₀ h0).mpr (by linarith [hh.2])

theorem left_continuous (H : LeftData T n b s) :
    Tendsto (best T n b) (𝓝[<] s) (𝓝 (best T n b s)) := by
  obtain ⟨a,ha,_⟩ := left_first H
  have ht : Tendsto (fun r : ℝ => r) (𝓝[<] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun r => s-r) (𝓝[<] s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.const_sub s,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.mpr (show r < s from hr)
  have hz := (((left_slope H ha).comp hh).mul (hh.mono_right nhdsWithin_le_nhds)).add_const
    (best T n b s)
  rw [mul_zero,zero_add] at hz
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply,div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (show r < s from hr))),
    gainLeft,sub_sub_cancel,sub_add_cancel]

theorem zero_continuous (H : ZeroData T n b) :
    ContinuousWithinAt (best T n b) (Ici 0) 0 := by
  obtain ⟨a,_,_,ha,_⟩ := zero_coefficient H
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hz := (ha.mul ht).const_sub (best T n b 0)
  rw [mul_zero,sub_zero] at hz
  rw [← continuousWithinAt_Ioi_iff_Ici,ContinuousWithinAt]
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [div_mul_cancel₀ _ (ne_of_gt (show 0 < h from hh)),zeroLoss,sub_sub_cancel]

theorem upper_semicontinuous (H : ZeroData T n b) :
    UpperSemicontinuousOn (best T n b)
      {t | 0 ≤ t ∧ (levelAt (V := V) n b t).Nonempty} := by
  intro t ht a ha
  rcases ht.1.eq_or_lt with h|h
  · subst t
    filter_upwards [self_mem_nhdsWithin] with u hu using
      (H.antitone le_rfl hu.1 hu.2).trans_lt ha
  have hl := left_continuous (s := t) (T := T) (n := n) (b := b)
    ⟨H.list,H.wide,h,H.compact,ht.2⟩
  obtain ⟨c,hc,hca⟩ := (nhdsLT_basis t).eventually_iff.mp (hl.eventually_lt_const ha)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hc)] with u hu hl'
  rcases lt_or_ge u t with hs|hs
  · exact hca ⟨hl',hs⟩
  exact (H.antitone h.le hs hu.2).trans_lt ha


/-- One constant interval already forces a vertex injection. -/
theorem strict_decrease (H : ZeroData T n b)
    (hfin : (Set.extremePoints ℝ (container n b)).Finite)
    (hcard : (Set.extremePoints ℝ (container n b)).ncard < Nat.card V) :
    StrictAntiOn (best T n b) {t | 0 < t ∧ (levelAt (V := V) n b t).Nonempty} := by
  intro u hu t ht hut
  have hle := H.antitone hu.1.le hut.le ht.2
  refine lt_of_le_of_ne hle fun he => ?_
  have h : LeftData T n b t := ⟨H.list,H.wide,ht.1,H.compact,ht.2⟩
  have ht' : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hc : ∀ᶠ a : ℝ in 𝓝[>] 0, gainLeft T n b t a = 0 := by
    filter_upwards [self_mem_nhdsWithin,ht'.eventually_lt_const (sub_pos.mpr hut)] with a ha hb
    have h0 : 0 < a := ha
    have hm : u ≤ t-a := by linarith
    have hn : t-a ≤ t := by linarith
    have hp := hu.1.le.trans hm
    exact sub_eq_zero.mpr (le_antisymm ((H.antitone hu.1.le hm
      (ht.2.mono (nested hp hn))).trans he.ge) (H.antitone hp hn ht.2))
  obtain ⟨a,ha,_⟩ := left_first h
  have hz : a = 0 := tendsto_nhds_unique (left_slope h ha)
    (tendsto_const_nhds.congr' (hc.mono fun _ hh => by simp only [hh,zero_div]))
  subst a
  obtain ⟨q,hq,_,hl⟩ := left_second h ha
  have hz : q = 0 := tendsto_nhds_unique hl
    (tendsto_const_nhds.congr' (hc.mono fun _ hh => by simp only [hh,zero_div]))
  subst q
  exact (not_le.mpr hcard) (left_vertex_bound h ha hq hfin)

end Separation.Geometry
