import Separation.JumpWidth

/-! # Counting true drops from an interval cover of the attained scores

This file works directly with the optimum in the square and its strict
right trace. The geometric production of the covers in MovingPeak and
WholePeak is analytic. No piecewise differentiability is needed here.
-/

noncomputable section
namespace Separation.Square.Jump
open Set Filter Topology Geometry Distance
open scoped Classical

namespace ScoreCover

variable {n : ℕ} {a b t y η : ℝ}

/-- A level between the right trace and the last value is crossed at an
interior spacing. The inequality is allowed to be equality at either end. -/
theorem crossing (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b)
    (hb : Room n b) (hy : y ∈ Ioo (value n b) (right n a)) :
    ∃ t ∈ Ioo a b, right n t ≤ y ∧ y ≤ value n t := by
  obtain ⟨s,hs,hfeas⟩ := hb
  have hroom (x : ℝ) (hx : x ≤ b) : Room n x := ⟨s,hx.trans_lt hs,hfeas⟩
  have H := zero_eligible (Fin n) (by simpa using hn)
  have hc : UpperSemicontinuousOn (value n) (Icc a b) := by
    intro x hx c hxc
    have huc := (upper_semicontinuous H).mono (t := Icc a b) fun u hu =>
      ⟨(ha.trans_le hu.1).le,hfeas.mono (nested (ha.trans_le hu.1).le (hu.2.trans hs.le))⟩
    unfold value at hxc
    filter_upwards [huc x hx (2*c) (by linarith)] with r hr
    unfold value
    linarith
  let S := {x ∈ Icc a b | y ≤ value n x}
  have hclosed : IsClosed S := by
    have h := (upperSemicontinuousOn_iff_isClosed_hypograph isClosed_Icc).mp hc
    exact h.preimage (continuous_id.prodMk (continuous_const (y := y)))
  have h0 : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (right_limit hn ha (hroom a hab.le)).eventually (lt_mem_nhds hy.2)
  have hr := h0.eventually (gt_mem_nhds (sub_pos.mpr hab))
  have hp0 : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨δ,hp,hd,hv⟩ := (hp0.and (hr.and hl)).exists
  have hδ : 0 < δ := hp
  have hδ' : δ < b-a := hd
  have he : a+δ ∈ S := ⟨⟨by linarith,by linarith⟩,le_of_lt hv⟩
  have hcomp := isCompact_Icc.of_isClosed_subset hclosed (show S ⊆ Icc a b from fun _ h => h.1)
  obtain ⟨t,ht,hm⟩ := hcomp.exists_isMaxOn ⟨a+δ,he⟩ continuous_id.continuousOn
  have hat : a < t := lt_of_lt_of_le (by linarith : a < a+δ) (hm he)
  have htb : t < b := ht.1.2.lt_of_ne (by
    rintro rfl
    exact hy.1.not_ge ht.2)
  refine ⟨t,⟨hat,htb⟩,?_,ht.2⟩
  apply le_of_tendsto (right_limit hn (ha.trans hat) (hroom t htb.le))
  filter_upwards [self_mem_nhdsWithin,h0.eventually (gt_mem_nhds (sub_pos.mpr htb))]
    with d hp' hd'
  have hp'' : 0 < d := hp'
  have hd'' : d < b-t := hd'
  by_contra! h
  have hmem : t+d ∈ S := ⟨⟨by linarith,by linarith⟩,h.le⟩
  have ht' : t+d ≤ t := hm hmem
  linarith

def large (n : ℕ) (a b η : ℝ) : Finset ℝ :=
  (eventsOn n (Ioo a b)).filter (fun t => η < drop n t)

lemma mem_large : t ∈ large n a b η ↔ Event n t ∧ t ∈ Ioo a b ∧ η < drop n t := by
  simp [large,eventsOn,and_assoc]

lemma large_le (n : ℕ) (a b η : ℝ) : (large n a b η).card ≤ J n := by
  have h : large n a b η ⊆ (event_finite n).toFinset := by
    intro t ht
    exact (event_finite n).mem_toFinset.mpr (mem_large.mp ht).1
  simpa [J,Set.ncard_eq_toFinset_card _ (event_finite n)] using Finset.card_le_card h

variable {ι : Type*} {s : Finset ι} {l u : ι → ℝ}

/-- Enlarge each interval in the cover downwards by the threshold.
Any other intermediate level is in the gap of a larger true jump. -/
theorem loss (hn : 2 ≤ n) (ha : 0 < a) (hab : a < b) (hb : Room n b)
    (hη : 0 ≤ η) (hord : ∀ i ∈ s, l i ≤ u i)
    (hc : ∀ t ∈ Ioo a b, ∃ i ∈ s, l i ≤ value n t ∧ value n t ≤ u i) :
    right n a - value n b ≤ (∑ i ∈ s, (u i-l i)) + (s.card:ℝ)*η +
      ∑ t ∈ large n a b η, drop n t := by
  let A := large n a b η
  let d : ι ⊕ ℝ → ℝ := Sum.elim (fun i => l i-η) (right n)
  let e : ι ⊕ ℝ → ℝ := Sum.elim u (value n)
  have h : right n a - value n b ≤ ∑ i ∈ s.disjSum A, (e i-d i) := by
    apply closed_cover_length
    · rintro (i|t) hi
      · exact (sub_le_self _ hη).trans (hord i (Finset.inl_mem_disjSum.mp hi))
      · have hp := (mem_large.mp (Finset.inr_mem_disjSum.mp hi)).1.2.2
        exact (sub_pos.mp hp).le
    intro y hy
    obtain ⟨t,ht,hr,hv⟩ := crossing hn ha hab hb hy
    by_cases hx : η < drop n t
    · have he : Event n t := ⟨ha.trans ht.1,by
        obtain ⟨r,hb',hf⟩ := hb
        exact ⟨r,ht.2.trans hb',hf⟩,hη.trans_lt hx⟩
      exact ⟨Sum.inr t,Finset.inr_mem_disjSum.mpr (mem_large.mpr ⟨he,ht,hx⟩),hr,hv⟩
    obtain ⟨i,hi,h₁,h₂⟩ := hc t ht
    refine ⟨Sum.inl i,Finset.inl_mem_disjSum.mpr hi,?_,hv.trans h₂⟩
    change l i - η ≤ y
    unfold drop at hx
    linarith
  rw [Finset.sum_disjSum] at h
  change right n a - value n b ≤ (∑ i ∈ s, (u i-(l i-η))) +
    ∑ t ∈ large n a b η, drop n t at h
  simpa only [← sub_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using h

/-- The finite numerical margins supplied, eventually, by WholePeak §7.
The cover is indexed by naturals for convenience when applying this to a
sequence. The strict endpoints of the window are excluded from the count. -/
structure Window (n k : ℕ) (C : ℝ) where
  a : ℝ
  b : ℝ
  ids : Finset ℕ
  lower : ℕ → ℝ
  upper : ℕ → ℝ
  hn : 2 ≤ n
  hk : 0 < k
  ha : 0 < a
  hab : a < b
  hb : Room n b
  gap : 4/25 ≤ right n a - value n b
  cover : ∀ t ∈ Ioo a b, ∃ i ∈ ids, lower i ≤ value n t ∧ value n t ≤ upper i
  ordered : ∀ i ∈ ids, lower i ≤ upper i
  length : (∑ i ∈ ids, (upper i-lower i)) ≤ 1/2000
  number : (ids.card:ℝ) ≤ (149/100000) * k
  cap : ∀ t ∈ Ioo a b, drop n t ≤ C/k

namespace Window

variable {k : ℕ} {C : ℝ} (w : Window n k C)

def selected (w : Window n k C) : Finset ℝ := large n w.a w.b (100/k)

theorem selected_iff : t ∈ w.selected ↔ Event n t ∧ t ∈ Ioo w.a w.b ∧ 100/k < drop n t :=
  mem_large

theorem mass : 1/100 < ∑ t ∈ w.selected, drop n t := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast w.hk
  have h := loss w.hn w.ha w.hab w.hb (by positivity : (0:ℝ) ≤ 100/k) w.ordered w.cover
  have hnum : (w.ids.card:ℝ) * (100/k) ≤ 149/1000 := by
    rw [← mul_div_assoc,div_le_iff₀ hk]
    linarith only [w.number]
  unfold selected
  linarith only [w.gap,h,w.length,hnum]

theorem count (hC : 0 < C) : (k:ℝ)/(100*C) < w.selected.card := by
  have hk : 0 < (k:ℝ) := by exact_mod_cast w.hk
  have h := w.mass.trans_le (Finset.sum_le_sum (fun t ht =>
    w.cap t ((w.selected_iff.mp ht).2.1)))
  rw [Finset.sum_const,nsmul_eq_mul,← mul_div_assoc,lt_div_iff₀ hk] at h
  rw [div_lt_iff₀ (by positivity : 0 < 100*C)]
  linarith only [h]

theorem count_J (w : Window n k C) (hC : 0 < C) : (k:ℝ)/(100*C) < J n := by
  exact (w.count hC).trans_le (Nat.cast_le.mpr (large_le _ _ _ _))

end Window

/-- Only the chosen populations are required to have windows. -/
theorem subsequence {N k : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hk : Tendsto k atTop atTop)
    (hw : ∀ᶠ j in atTop, Nonempty (Window (N j) (k j) C)) :
    Tendsto (fun j => J (N j)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨B,hB⟩ := exists_nat_gt ((b:ℝ)*(100*C))
  filter_upwards [hw,hk.eventually (eventually_ge_atTop B)] with j hj hkj
  obtain ⟨w⟩ := hj
  have hbk : (b:ℝ) < (k j:ℝ)/(100*C) :=
    (lt_div_iff₀ (by positivity : 0 < 100*C)).mpr (hB.trans_le (Nat.cast_le.mpr hkj))
  exact le_of_lt (Nat.cast_lt.mp (hbk.trans (w.count_J hC)))

theorem unbounded {N k : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (hk : Tendsto k atTop atTop)
    (hw : ∀ᶠ j in atTop, Nonempty (Window (N j) (k j) C)) :
    ∀ b, ∃ n, b < J n := by
  intro b
  obtain ⟨j,hj⟩ := ((subsequence hC hk hw).eventually (eventually_gt_atTop b)).exists
  exact ⟨N j,hj⟩

end ScoreCover
end Separation.Square.Jump
