import Separation.RootLimit

/-! # Weighted substitution in an analytic polynomial
Replace t by t^m, the unknown by t^a y, and divide by t^b. The exposed
coefficients are exactly those of weight b. No formal power series are used. -/
noncomputable section
namespace Separation.Ramification
open Filter Topology Set Polynomial
open scoped Classical
variable {p : Family} {m a b : ℕ}

structure Factors (p : Family) where
  N : ℕ
  deg : ∀ t, (p t).natDegree < N
  ord : ℕ → ℕ
  u : ℕ → ℝ → ℝ
  analytic : ∀ i, AnalyticAt ℝ (u i) 0
  eqn : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, (p t).coeff i = t^(ord i) * u i t
  unit : ∀ i, u i 0 = 0 → u i = 0
  small : ∀ i, u i 0 ≠ 0 → i < N

lemma Good.factors (h : Good p) : Nonempty (Factors p) := by
  obtain ⟨N,hN⟩ := h.bounded
  have hf (i) : ∃ n : ℕ, ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
      (∀ᶠ t in 𝓝 (0:ℝ), (p t).coeff i = t^n * g t) ∧
      (g 0 = 0 → g = 0) ∧ (N ≤ i → g = 0) := by
    by_cases hz : ∀ᶠ t in 𝓝 (0:ℝ), (p t).coeff i = 0
    · exact ⟨0,fun _ => 0,analyticAt_const,by simpa using hz,fun _ => rfl,fun _ => rfl⟩
    obtain ⟨n,g,hg,hn,he⟩ := (h.coeff i).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
    refine ⟨n,g,hg,by simpa using he,fun he => (hn he).elim,fun hi => ?_⟩
    exact (hz (Eventually.of_forall fun t =>
      coeff_eq_zero_of_natDegree_lt ((hN t).trans_le hi))).elim
  choose o u hu he hz hl using hf
  refine ⟨⟨N,hN,o,u,hu,?_,hz,fun i hi => lt_of_not_ge fun h => hi (by rw [hl i h];rfl)⟩⟩
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i ∈ Finset.range N, (p t).coeff i = t^(o i)*u i t :=
    (Finset.eventually_all _).mpr fun i _ => he i
  filter_upwards [hh] with t ht i
  by_cases hi : i < N
  · exact ht i (Finset.mem_range.mpr hi)
  rw [hl i (not_lt.mp hi),coeff_eq_zero_of_natDegree_lt ((hN t).trans_le (not_lt.mp hi))]
  simp

variable (w : Factors p)

lemma Factors.nz (i : ℕ) (hi : w.u i 0 ≠ 0) :
    ¬ ∀ᶠ t in 𝓝 (0:ℝ), (p t).coeff i = 0 := by
  intro he
  have h := (w.analytic i).continuousAt.eventually (isOpen_ne.mem_nhds hi)
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), (p t).coeff i = 0 ∧
      (∀ j, (p t).coeff j = t^(w.ord j) * w.u j t) ∧ w.u i t ≠ 0 :=
    (he.and (w.eqn.and h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨e,he',hu⟩,ht⟩ := (hh.and self_mem_nhdsWithin).exists
  exact mul_ne_zero (pow_ne_zero _ (show 0 < t from ht).ne') hu ((he' i).symm.trans e)

def Factors.scale (m a b : ℕ) (t : ℝ) : ℝ[X] :=
  ∑ i ∈ Finset.range w.N,
    monomial i (t ^ (m*w.ord i+a*i-b) * w.u i (t^m))

lemma Factors.coefficient (m a b : ℕ) (i : ℕ) (t : ℝ) :
    (w.scale m a b t).coeff i = t^(m*w.ord i+a*i-b) * w.u i (t^m) := by
  rw [scale,finset_sum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [coeff_monomial,h]
  intro hi
  have hv := w.unit i (by by_contra hn;exact hi (Finset.mem_range.mpr (w.small i hn)))
  simp [hv]

lemma Factors.deg_scale (m a b : ℕ) (t : ℝ) : (w.scale m a b t).natDegree < w.N := by
  have hp := w.deg t
  apply lt_of_le_of_lt (b := w.N-1) _ (by omega)
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [w.coefficient,w.unit i (by by_contra h;have := w.small i h;omega)]
  simp

lemma Factors.good (hm : 0 < m) (a b : ℕ) : Good (w.scale m a b) := by
  refine ⟨⟨w.N,w.deg_scale m a b⟩,fun i => ?_⟩
  simp_rw [w.coefficient]
  have hh : AnalyticAt ℝ (fun x : ℝ => x^m) 0 := analyticAt_id.pow m
  have hu : AnalyticAt ℝ (w.u i) ((0:ℝ)^m) := by rw [zero_pow hm.ne'];exact w.analytic i
  exact (analyticAt_id.pow _).mul (hu.comp (f := fun t : ℝ => t^m) hh)

def Fits (w : Factors p) (m a b : ℕ) := ∀ i, w.u i 0 ≠ 0 → b ≤ m * w.ord i + a * i

lemma Factors.face (hm : 0 < m) (hw : Fits w m a b) (i : ℕ) :
    (w.scale m a b 0).coeff i = if m*w.ord i+a*i = b then w.u i 0 else 0 := by
  rw [coefficient,zero_pow hm.ne']
  by_cases hi : w.u i 0 = 0
  · simp [hi]
  split
  · rename_i he
    rw [he,Nat.sub_self,pow_zero,one_mul]
  rename_i hn
  rw [zero_pow (Nat.sub_pos_of_lt ((hw i hi).lt_of_ne (Ne.symm hn))).ne',zero_mul]

lemma Factors.scaled (hm : 0 < m) (hw : Fits w m a b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, t^b * (w.scale m a b t).coeff i =
      (p (t^m)).coeff i * (t^a)^i := by
  filter_upwards [(pos_pow hm).eventually (w.eqn.filter_mono nhdsWithin_le_nhds)] with t ht i
  rw [w.coefficient,ht i]
  by_cases hn : w.u i 0 = 0
  · simp [w.unit i hn]
  rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (hw i hn),pow_add,pow_mul,pow_mul]
  ring

lemma Factors.eval_scaled (hm : 0 < m) (hw : Fits w m a b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, t^b * (w.scale m a b t).eval y =
      (p (t^m)).eval (t^a * y) := by
  filter_upwards [w.scaled hm hw] with t ht y
  rw [eval_eq_sum_range' (w.deg_scale m a b t),eval_eq_sum_range' (w.deg _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc,ht i,mul_pow,mul_assoc]

end Separation.Ramification
