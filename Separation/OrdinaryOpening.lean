import Separation.Value

/-! # The actual maximum opening in an ordinary-spacing ball -/
noncomputable section
namespace Separation.Geometry
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}

def openings (n : F → E) (b : F → ℝ) (x : V → E) (s r : ℝ) :=
  {u : ℝ | 0 ≤ u ∧ ∃ y ∈ Metric.closedBall x r, y ∈ levelAt n b (s+u)}

def omegaAt (n : F → E) (b : F → ℝ) (x : V → E) (s r : ℝ) :=
  sSup (openings n b x s r)

omit [Fintype F] in
theorem opening_max (ht : PairList T) (hs : 0 < s)
    (hc : IsCompact (levelAt (V := V) n b 0)) (hx : x ∈ levelAt n b s)
    {r : ℝ} (hr : 0 ≤ r) : IsGreatest (openings n b x s r) (omegaAt n b x s r) := by
  let δ (y : V → E) := T.inf' ht.existsPair fun e => ‖y e.1 - y e.2‖
  have hd : Continuous δ := by
    have h := Continuous.finset_inf' (f := fun e (y : V → E) => ‖y e.1 - y e.2‖)
      ht.existsPair fun i _ => ((continuous_apply i.1).sub (continuous_apply i.2)).norm
    convert h using 1
    funext y
    rw [Finset.inf'_apply]
  have bound (t : ℝ) (y : V → E) (hy : y ∈ levelAt n b t) : t ≤ δ y := by
    apply (Finset.le_inf'_iff _ _).mpr
    intro e he
    nlinarith [hy.1 _ _ (ht.proper e he),norm_nonneg (y e.1-y e.2)]
  have h : x ∈ levelAt n b 0 ∩ Metric.closedBall x r :=
    ⟨level_subset_zero s hx,Metric.mem_closedBall_self hr⟩
  obtain ⟨z,hz,hm⟩ := (hc.inter_right Metric.isClosed_closedBall).exists_isMaxOn
    ⟨x,h⟩ hd.continuousOn
  have hpos := (bound s x hx).trans (hm h)
  have hg : IsGreatest (openings n b x s r) (δ z - s) := by
    refine ⟨⟨sub_nonneg.mpr hpos,z,hz.2,fun i j hij => ?_,hz.1.2⟩,?_⟩
    · rw [add_zero,add_comm s,sub_add_cancel]
      apply pow_le_pow_left₀ (hs.le.trans hpos)
      rcases ht.covers i j hij with he|he
      · exact Finset.inf'_le _ he
      rw [norm_sub_rev]
      exact Finset.inf'_le _ he
    rintro u ⟨_,y,hy,hf⟩
    exact le_sub_iff_add_le.mpr ((add_comm u s).trans_le
      ((bound _ _ hf).trans (hm ⟨level_subset_zero _ hf,hy⟩)))
  rwa [omegaAt,hg.csSup_eq]

omit [Fintype F] in
lemma openings_squared {r : ℝ} (ht : PairList T) (hs : 0 < s)
    (hc : IsCompact (levelAt (V := V) n b 0)) (hx : x ∈ levelAt n b s) (hr : 0 ≤ r)
    {z : V → E} (hz : ‖z‖ ≤ r) {u : ℝ} (hu : 0 ≤ u)
    (hy : RealFeas n b (s^2) (x+z) u) :
    u ≤ 2*s*omegaAt n b x s r + (omegaAt n b x s r)^2 := by
  have h0 := Real.sq_sqrt (add_nonneg (sq_nonneg s) hu)
  have h1 : s ≤ Real.sqrt (s^2+u) := by nlinarith [Real.sqrt_nonneg (s^2+u)]
  have h2 : Real.sqrt (s^2+u)-s ∈ openings n b x s r := by
    refine ⟨sub_nonneg.mpr h1,x+z,?_,fun i j hij => ?_,hy.2⟩
    · rwa [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left]
    rw [add_comm s,sub_add_cancel,h0,add_zero]
    exact hy.1 i j hij
  have h3 := (opening_max ht hs hc hx hr).2 h2
  nlinarith [pow_le_pow_left₀ (Real.sqrt_nonneg (s^2+u))
    (show Real.sqrt (s^2+u) ≤ s + omegaAt n b x s r by linarith) 2]

variable [FiniteDimensional ℝ E]

/-- In ordinary spacing the maximum is attained and its exact order is
controlled by the same deletion depth as in the squared model. -/
theorem ordinary_opening (ht : PairList T) (hs : 0 < s)
    (hc : IsCompact (levelAt (V := V) n b 0)) (hx : x ∈ levelAt n b s)
    (ha : (pairs (active x n b (s^2))).Nonempty) :
    (core (model x n) (active x n b (s^2)) ≠ ∅ →
      ∀ᶠ r in 𝓝[>] 0, omegaAt n b x s r = 0) ∧
    (core (model x n) (active x n b (s^2)) = ∅ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ r in 𝓝[>] 0,
        c * r^(2^rounds n b (s^2) x : ℕ) ≤ omegaAt n b x s r ∧
        omegaAt n b x s r ≤ C * r^(2^rounds n b (s^2) x : ℕ)) := by
  let w := omegaAt n b x s
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  have h0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hf (r) (hr : 0 < r) : 0 ≤ w r ∧ ∃ z : V → E, ‖z‖ ≤ r ∧
      RealFeas n b (s^2) (x+z) (2*s*w r+(w r)^2) := by
    obtain ⟨hu,y,hy,hg⟩ := (opening_max ht hs hc hx hr.le).1
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    refine ⟨hu,y-x,hy,?_⟩
    rw [add_comm x,sub_add_cancel]
    refine ⟨fun i j hij => ?_,hg.2⟩
    rw [show s^2 + (2*s*w r + (w r)^2) = (s + w r)^2 + 0 by ring]
    exact hg.1 i j hij
  constructor
  · intro h
    obtain ⟨δ,hd,hn⟩ := (no_gain_iff_core_nonempty x n b _ hx).mpr h
    filter_upwards [hp,h0.eventually_lt_const hd] with r hr hδ
    obtain ⟨hw,z,hz,hf⟩ := hf r hr
    exact le_antisymm (le_of_not_gt fun hu => hn z _ (hz.trans_lt hδ)
      (add_pos_of_pos_of_nonneg (mul_pos (by positivity) hu) (sq_nonneg _)) hf) hw
  intro h
  let m := (2^rounds n b (s^2) x : ℕ)
  obtain ⟨⟨C,hC,hu⟩,c,hc',δ,hd,hl⟩ := real_exact_order x n b _ hx ha h
  have hm : 0 < m := by unfold m; positivity
  have ht0 : Tendsto (fun r => C*r^m) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow hm.ne'] using (h0.pow m).const_mul C
  refine ⟨c/(2*s+1),C/(2*s),by positivity,by positivity,?_⟩
  filter_upwards [hp,h0.eventually_lt_const hd,h0.eventually_lt_const one_pos,
    ht0.eventually_lt_const one_pos] with r hr hδ hr' ht'
  obtain ⟨hw,z,hz,hz'⟩ := hf r hr
  have hb : 2*s*w r+(w r)^2 ≤ C*r^m :=
    (hu _ _ (hz.trans hr'.le) (by positivity) hz').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz m) hC.le)
  obtain ⟨v,hv,hv'⟩ := hl r hr hδ
  have he : c*r^m ≤ 2*s*w r+(w r)^2 := openings_squared ht hs hc hx hr.le hv
    (mul_nonneg hc'.le (pow_nonneg hr.le m)) hv'
  have hw' : w r ≤ 1 := by nlinarith [mul_nonneg hs.le hw]
  change c / (2*s+1) * r^m ≤ w r ∧ w r ≤ C / (2*s) * r^m
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (w r)]

end Separation.Geometry
