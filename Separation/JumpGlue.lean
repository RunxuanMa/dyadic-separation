import Separation.JumpGlueSlopes

/-! # A failed midpoint test forces a jump or a downward turn

Maximize the score minus a chord line and take the *leftmost* maximizer.
The exact one-sided lower support from the linearized program rules out
equality of the left slope and the chord slope. This avoids any hypotheses
about where smooth branches join. The endpoints may themselves be jumps.
-/
noncomputable section
namespace Separation.Square.Jump
open Geometry Distance Filter Topology Set

lemma first_max {f : ℝ → ℝ} {a b m M : ℝ}
    (hc : UpperSemicontinuousOn f (Icc a b)) (hb : ∀ x ∈ Icc a b, f x ≤ M)
    (hm : m ∈ Icc a b) (hl : f a < f m) (hr : f b < f m) :
    ∃ t ∈ Ioo a b, (∀ x ∈ Icc a b, f x ≤ f t) ∧
      ∀ x ∈ Icc a b, x < t → f x < f t := by
  let S := (Icc a b ×ˢ Icc (f m) M) ∩ {z : ℝ × ℝ | z.1 ∈ Icc a b ∧ z.2 ≤ f z.1}
  have hs : IsCompact S := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((upperSemicontinuousOn_iff_isClosed_hypograph isClosed_Icc).mp hc)
  have hg (x : ℝ) (hx : x ∈ Icc a b) (he : f m ≤ f x) : (x,f x) ∈ S :=
    ⟨⟨hx,he,hb x hx⟩,hx,le_rfl⟩
  obtain ⟨z,hz,hz'⟩ := hs.exists_isMaxOn ⟨_,hg m hm le_rfl⟩ continuous_snd.continuousOn
  have hmz : f m ≤ z.2 := hz.1.2.1
  have ht := hs.inter_right (isClosed_le (continuous_const (y := z.2)) continuous_snd)
  obtain ⟨⟨t,v⟩,⟨hts,hv⟩,ht'⟩ := ht.exists_isMinOn ⟨z,hz,show z.2 ≤ z.2 from le_rfl⟩ continuous_fst.continuousOn
  have htI : t ∈ Icc a b := hts.1.1
  have hzt : z.2 ≤ f t := le_trans (show z.2 ≤ v from hv) hts.2.2
  have hpeak (x : ℝ) (hx : x ∈ Icc a b) : f x ≤ f t := by
    rcases le_total (f x) (f m) with h | h
    · exact h.trans (hmz.trans hzt)
    exact (show f x ≤ z.2 from hz' (hg _ hx h)).trans hzt
  refine ⟨t,⟨htI.1.lt_of_ne ?_,htI.2.lt_of_ne ?_⟩,hpeak,?_⟩
  · exact fun h => (hl.trans_le (hpeak m hm)).ne (congrArg f h)
  · exact fun h => (hr.trans_le (hpeak m hm)).ne (congrArg f h.symm)
  intro x hx hxt
  by_contra! he
  exact hxt.not_ge (ht' (a := (x,f x)) ⟨hg _ hx ((hpeak m hm).trans he),hzt.trans he⟩)

variable {n : ℕ} {t a b : ℝ}

lemma continuous_of_no_event (hn : 2 ≤ n) (ht : 0 < t) (hr : Room n t)
    (he : ¬ Event n t) : ContinuousAt (value n) t := by
  have H := zero_eligible (Fin n) (by simpa using hn)
  have h0 : drop n t ≤ 0 := le_of_not_gt fun h => he ⟨ht,hr,h⟩
  have eq : value n t = right n t := sub_eq_zero.mp (h0.antisymm (drop_bound hn ht hr).1)
  have hright := right_limit hn ht hr
  rw [← eq] at hright
  obtain ⟨s,hs,hs'⟩ := hr
  have hleft := left_continuous (T := allPairs (Fin n)) (n := N) (b := B) (s := t)
    ⟨H.list,H.wide,ht,H.compact,hs'.mono (nested ht.le hs.le)⟩
  refine continuousAt_iff_continuous_left'_right'.mpr ⟨hleft.div_const 2,?_⟩
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg : Tendsto (fun r => r-t) (𝓝[>] t) (𝓝[>] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.sub_const t,?_⟩
    filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.mpr (show t < r from hr)
  simpa only [Function.comp_def,add_sub_cancel] using hright.comp hg

lemma left_support (hn : 2 ≤ n) (ht : 0 < t) (hr : Room n t) :
    ∃ l : ℝ, Tendsto (quotient n t) (𝓝[<] 0) (𝓝 l) ∧
      ∀ᶠ h : ℝ in 𝓝[>] 0, value n t - h*l ≤ value n (t-h) := by
  have H := zero_eligible (Fin n) (by simpa using hn)
  obtain ⟨s,hs,hs'⟩ := hr
  have hd : LeftData (allPairs (Fin n)) N B t :=
    ⟨H.list,H.wide,ht,H.compact,hs'.mono (nested ht.le hs.le)⟩
  obtain ⟨d,hg,_⟩ := left_first hd
  refine ⟨-d/2,?_,?_⟩
  · have hi : Tendsto (fun h : ℝ => h) (𝓝[<] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hneg : Tendsto (fun h : ℝ => -h) (𝓝[<] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.neg,?_⟩
      filter_upwards [self_mem_nhdsWithin] with h hh using neg_pos.mpr (show h < 0 from hh)
    refine ((((left_slope hd hg).comp hneg).neg).div_const 2).congr' ?_
    filter_upwards with h
    simp only [Function.comp_apply,quotient,gainLeft,sub_neg_eq_add,div_neg,neg_neg]
    delta value
    ring
  filter_upwards [lower_linear hd hg.1] with h hh
  unfold gainLeft at hh
  unfold value
  linarith

/-- An interior first maximum after removing a line has a strictly larger
left derivative than the line and a right derivative no larger than it. -/
theorem break_at_first_max (hn : 2 ≤ n) (ht : 0 < t) (hr : Room n t) (p : ℝ)
    (hl : ∀ᶠ h : ℝ in 𝓝[>] 0, value n (t-h) - p*(t-h) < value n t - p*t)
    (hu : ∀ᶠ h : ℝ in 𝓝[>] 0, value n (t+h) - p*(t+h) ≤ value n t - p*t) :
    t ∈ breaks n := by
  by_cases he : Event n t
  · exact Or.inl he
  obtain ⟨l,hd,hs⟩ := left_support hn ht hr
  have h0 : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨h,hh,h₁,h₂⟩ := (h0.and (hs.and hl)).exists
  have hp : p < l := (mul_lt_mul_iff_right₀ hh).mp (by linarith)
  refine Or.inr ⟨ht,hr,continuous_of_no_event hn ht hr he,l,hd,?_⟩
  have hq : ∀ᶠ h in 𝓝[>] (0:ℝ), quotient n t h ≤ p := by
    filter_upwards [h0,hu] with h hh h₃
    exact (div_le_iff₀ hh).mpr (by linarith)
  rcases right_alternative n t p hq with hb | ⟨r,hr',hlim⟩
  · exact Or.inl hb
  exact Or.inr ⟨r,hr'.trans_lt hp,hlim⟩

theorem midpoint_feasible (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b)
    (hb : (levelAt (V := Fin n) N B b).Nonempty)
    (hd : Disjoint (Ioo a b) (breaks n)) :
    2 * value n ((a+b)/2) ≤ value n a + value n b := by
  by_contra! h
  have H := zero_eligible (Fin n) (by simpa using hn)
  let p := (value n b - value n a)/(b-a)
  let m := (a+b)/2
  let g := fun x => value n x - p*x
  have eq : p * (b-a) = value n b - value n a := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  have hc : UpperSemicontinuousOn (value n) (Icc a b) := by
    intro x hx c hxc
    have huc := (upper_semicontinuous H).mono (t := Icc a b) fun u hu =>
      ⟨(ha.trans_le hu.1).le,hb.mono (nested (ha.trans_le hu.1).le hu.2)⟩
    unfold value at hxc
    filter_upwards [huc x hx (2*c) (by linarith)] with r hr
    unfold value
    linarith
  have hg : UpperSemicontinuousOn g (Icc a b) := by
    simp only [g,sub_eq_add_neg]
    exact hc.add (continuous_const.mul continuous_id).neg.continuousOn.upperSemicontinuousOn
  obtain ⟨y,_,hy⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le)
    (continuous_const.mul continuous_id : Continuous (fun u => p*u)).continuousOn
  have hbd (x) (hx : x ∈ Icc a b) : g x ≤ value n a - p*y := by
    have hs := H.antitone ha.le hx.1 (hb.mono (nested (ha.trans_le hx.1).le hx.2))
    exact sub_le_sub (div_le_div_of_nonneg_right hs (by norm_num)) (hy hx)
  have hm : m ∈ Icc a b := ⟨by unfold m;linarith,by unfold m;linarith⟩
  obtain ⟨t,ht,hmax,hmin⟩ := first_max hg hbd hm (by unfold g m;linarith) (by unfold g m;linarith)
  have ht0 : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  apply disjoint_left.mp hd ht
  apply break_at_first_max hn (ha.trans ht.1) ⟨b,ht.2,hb⟩ p
  · filter_upwards [hp,ht0.eventually_lt_const (sub_pos.mpr ht.1)] with h hh he
    exact hmin _ ⟨by linarith,by linarith [ht.2]⟩ (by linarith)
  filter_upwards [hp,ht0.eventually_lt_const (sub_pos.mpr ht.2)] with h hh he
  exact hmax _ ⟨by linarith [ht.1],by linarith⟩

theorem midpoint (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hb : Room n b)
    (hd : Disjoint (Ioo a b) (breaks n)) :
    2 * value n ((a+b)/2) ≤ value n a + value n b := by
  obtain ⟨s,hs,hs'⟩ := hb
  exact midpoint_feasible hn ha hab (hs'.mono (nested (ha.trans hab).le hs.le)) hd

end Separation.Square.Jump
