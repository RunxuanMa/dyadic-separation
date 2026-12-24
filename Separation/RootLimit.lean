import Separation.AnalyticPolynomial

/-! # The limit of a bounded continuous branch and the drop in multiplicity -/
noncomputable section
namespace Separation.Ramification
open Filter Topology Set Polynomial
open scoped Classical
variable {p : Family} {k : ℕ} {z : ℝ} {f : ℝ → ℝ}

def Bounded (f : ℝ → ℝ) := ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), |f t| ≤ C
def Follows (p : Family) (f : ℝ → ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), ContinuousAt f t ∧ (p t).eval (f t) = 0

lemma to_zero : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

lemma pos_pow {m : ℕ} (hm : 0 < m) : Tendsto (fun t : ℝ => t^m) (𝓝[>] 0) (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by simpa [hm.ne'] using to_zero.pow m,
    Eventually.mono (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin) fun _ h => pow_pos h m⟩

lemma Good.lim (h : Good p) (h0 : p 0 ≠ 0) (hf : Follows p f) (hb : Bounded f) :
    ∃ z, Tendsto f (𝓝[>] 0) (𝓝 z) ∧ (p 0).eval z = 0 := by
  obtain ⟨M,hM⟩ := hb
  have hb' : Filter.map f (𝓝[>] 0) ≤ 𝓟 (Icc (-M) M) :=
    le_principal_iff.mpr (hM.mono fun _ ht => abs_le.mp ht)
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_mapClusterPt hb'
  have hr (x : ℝ) (hx : (p 0).eval x ≠ 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), (p t).eval x ≠ 0 :=
    (((h.analytic x).continuousAt.tendsto.comp
      (to_zero.prodMk_nhds (tendsto_const_nhds (x := x)))).eventually (isOpen_ne.mem_nhds hx))
  have hc : ∀ᶠ x : ℝ in 𝓝[≠] z, (p 0).eval x ≠ 0 :=
    (nhdsNE_le_cofinite z) (Polynomial.finite_setOf_isRoot h0).compl_mem_cofinite
  have ht : Tendsto f (𝓝[>] 0) (𝓝 z) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨x,hx,he⟩ := ((show ∀ᶠ x : ℝ in 𝓝[<] z, x ∈ Ioo a z from Ioo_mem_nhdsLT ha).and
        (hc.filter_mono (nhdsWithin_mono z (fun _ hy => ne_of_lt hy)))).exists
      obtain ⟨d,hd,hD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.and (hr x he))
      have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 d := Ioo_mem_nhdsGT hd
      obtain ⟨s,hs,hs'⟩ := ((hz.frequently (lt_mem_nhds hx.2)).and_eventually hv).exists
      filter_upwards [hv] with t ht
      by_contra! hle
      obtain ⟨u,hu,hu'⟩ := isPreconnected_Ioo.intermediate_value ht hs'
        (show ContinuousOn f (Ioo 0 d) from fun y hy => (hD hy).1.1.continuousWithinAt)
        (show x ∈ Icc (f t) (f s) from ⟨hle.trans hx.1.le,le_of_lt hs⟩)
      exact (hD hu).2 (hu' ▸ (hD hu).1.2)
    intro b hb
    obtain ⟨x,hx,he⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] z, x ∈ Ioo z b from Ioo_mem_nhdsGT hb).and
      (hc.filter_mono (nhdsWithin_mono z (fun _ hy => ne_of_gt hy)))).exists
    obtain ⟨d,hd,hD⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hf.and (hr x he))
    have hv : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo 0 d := Ioo_mem_nhdsGT hd
    obtain ⟨s,hs,hs'⟩ := ((hz.frequently (gt_mem_nhds hx.1)).and_eventually hv).exists
    filter_upwards [hv] with t ht
    by_contra! hle
    obtain ⟨u,hu,hu'⟩ := isPreconnected_Ioo.intermediate_value hs' ht
      (show ContinuousOn f (Ioo 0 d) from fun y hy => (hD hy).1.1.continuousWithinAt)
      (show x ∈ Icc (f s) (f t) from ⟨le_of_lt hs,hx.2.le.trans hle⟩)
    exact (hD hu).2 (hu' ▸ (hD hu).1.2)
  exact ⟨z,ht,tendsto_nhds_unique
    ((h.analytic z).continuousAt.tendsto.comp (to_zero.prodMk_nhds ht))
    (tendsto_const_nhds.congr' (hf.mono fun _ ht => ht.2.symm))⟩

lemma drop {m : ℕ} (hi : Initial p z m) (hd : (p 0).natDegree ≤ k+1)
    (hz : (p 0).coeff k = 0) (hl : ∃ i < k+1, (p 0).coeff i ≠ 0) : m < k+1 := by
  by_contra! he
  have hm : m ≤ k+1 := by
    by_contra! h'
    exact hi.1 (coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor]; omega))
  have hh := le_antisymm hm he
  subst m
  let c := (taylor z (p 0)).coeff (k+1)
  have hc : c ≠ 0 := hi.1
  have eq : taylor z (p 0) = monomial (k+1) c := by
    ext i
    rw [coeff_monomial]
    rcases lt_trichotomy i (k+1) with h|rfl|h
    · rw [if_neg h.ne',hi.2 i h]
    · simp [c]
    rw [if_neg h.ne,coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor];omega)]
  have hp : p 0 = C c * (X + C (-z))^(k+1) := by
    have e := congrArg (taylor (-z)) eq
    rwa [taylor_taylor,neg_add_cancel,taylor_zero,taylor_monomial] at e
  rw [hp,coeff_C_mul,coeff_X_add_C_pow,Nat.add_sub_cancel_left,
    pow_one] at hz
  have h' : z = 0 := neg_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc)).resolve_right
    (by exact_mod_cast (Nat.choose_pos (Nat.le_succ k)).ne'))
  obtain ⟨i,hi',hne⟩ := hl
  subst z
  exact hne (by simpa using hi.2 i hi')

end Separation.Ramification
