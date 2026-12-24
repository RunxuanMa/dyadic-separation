import Separation.Rates

/-! Compact global comparison. The trace is the closure of the strictly
feasible configurations. It can omit the maximizers at the old level. -/

noncomputable section
namespace Separation

open Filter Topology Set

def TwoSided (d : ℝ → ℝ) (q : ℝ) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
    a * h^q ≤ d h ∧ d h ≤ b * h^q

/-- d is the minimum loss at the perturbed spacing. -/
def Value {E : Type*} (ok : E → ℝ → Prop) (loss : E → ℝ) (d : ℝ → ℝ) : Prop :=
  ∀ᶠ h : ℝ in 𝓝[>] 0, (∃ y, ok y h ∧ loss y = d h) ∧
    (∀ y, ok y h → d h ≤ loss y)

variable {E : Type*} [NormedAddCommGroup E]
  {K : Set E} {ok : E → ℝ → Prop} {loss : E → ℝ} {d : ℝ → ℝ}

private theorem patch {k m : ℕ} {x : E} (hc : Continuous loss)
    (hx : 0 ≤ loss x)
    (atZero : loss x = 0 → k ≤ m ∧ LocalRate ok loss x m) :
    ∃ b : ℝ, 0 < b ∧ ∃ U ∈ 𝓝 x, ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ U,
      ok y h → b * h ^ exponent k ≤ loss y := by
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  rcases hx.eq_or_lt with he|he
  · obtain ⟨hkm,⟨b,hb,δ,hδ,hb'⟩,_⟩ := atZero he.symm
    refine ⟨b,hb,Metric.ball x δ,Metric.ball_mem_nhds x hδ,?_⟩
    filter_upwards [hp,ht.eventually_lt_const hδ,ht.eventually_lt_const one_pos] with h hh hd h1
    intro y hy hok
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh h1.le
      (exp_anti hkm)) hb.le).trans (hb' y hy h hh hd hok)
  · refine ⟨loss x/2,half_pos he,{y | loss x/2 < loss y},
      (isOpen_lt continuous_const hc).mem_nhds (half_lt_self he),?_⟩
    filter_upwards [hp,ht.eventually_lt_const one_pos] with h hh h1
    intro y hy _
    exact (mul_le_of_le_one_right (half_pos he).le
      (Real.rpow_le_one hh.le h1.le (exp_pos k).le)).trans (le_of_lt hy)

/-- Every maximizer of the right trace must be considered. Only one
minimizing-depth chart is needed to produce comparison configurations. -/
theorem global_order (hK : IsCompact K)
    (hin : ∀ y h, 0 < h → ok y h → y ∈ K)
    (hc : Continuous loss) (hn : ∀ y ∈ K, 0 ≤ loss y)
    (hv : Value ok loss d) (m : E → ℕ)
    (hr : ∀ x ∈ K, loss x = 0 → LocalRate ok loss x (m x))
    {x₀ : E} (hx : x₀ ∈ K) (hz : loss x₀ = 0)
    (hm : ∀ x ∈ K, loss x = 0 → m x₀ ≤ m x) : TwoSided d (exponent (m x₀)) := by
  classical
  have hp : ∀ x ∈ K, ∃ b : ℝ, 0 < b ∧ ∃ U ∈ 𝓝 x,
      ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ U, ok y h → b * h ^ exponent (m x₀) ≤ loss y :=
    fun x h => patch hc (hn x h) (fun e => ⟨hm x h e,hr x h e⟩)
  choose! b hb U hu he using hp
  obtain ⟨t,ht,hcov⟩ := hK.elim_nhds_subcover U hu
  have hne : t.Nonempty := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    exact ⟨i,(mem_iUnion.mp hi).choose⟩
  obtain ⟨j,hj,hmin⟩ := t.exists_min_image b hne
  obtain ⟨C,hC,hcmp⟩ := (hr x₀ hx hz).2
  have hall : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i ∈ t, ∀ y ∈ U i,
      ok y h → b i * h^exponent (m x₀) ≤ loss y :=
    (eventually_all_finset t).mpr fun i hi => he i (ht i hi)
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  refine ⟨b j,C,hb j (ht j hj),hC,?_⟩
  filter_upwards [hpos,hall,hcmp,hv] with h hh hz' hw hopt
  obtain ⟨y,hy,hy'⟩ := hopt.1
  obtain ⟨w,hfw,hw'⟩ := hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (hin y h hh hy))
  obtain ⟨hi',hyi⟩ := mem_iUnion.mp hi
  refine ⟨?_,(hopt.2 w hfw).trans hw'⟩
  rw [← hy']
  exact (mul_le_mul_of_nonneg_right (hmin i hi') (Real.rpow_pos_of_pos hh _).le).trans
    (hz' i hi' y hyi hy)

/-- The leading power is unique. This turns the two-sided estimate into
an exponent classification whenever a positive leading term exists. -/
theorem powers_ordered {p q a b : ℝ} (ha : 0 < a)
    (h : ∀ᶠ x : ℝ in 𝓝[>] 0, a*x^p ≤ b*x^q) : q ≤ p := by
  by_contra! hlt
  have ht := (pow_tends_zero (sub_pos.mpr hlt)).const_mul b
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hle : ∀ᶠ x : ℝ in 𝓝[>] 0, a ≤ b*x^(q-p) := by
    filter_upwards [hp,h] with x hx hd
    rw [Real.rpow_sub hx,← mul_div_assoc]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hx _)).mpr hd
  have hn : a ≤ b*0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht hle
  linarith

theorem TwoSided.unique {p q : ℝ} (h₁ : TwoSided d p) (h₂ : TwoSided d q) : p = q := by
  obtain ⟨a,b,ha,_,h⟩ := h₁
  obtain ⟨c,e,hc,_,g⟩ := h₂
  exact le_antisymm
    (powers_ordered (b := b) hc ((g.and h).mono fun _ hg => hg.1.1.trans hg.2.2))
    (powers_ordered (b := e) ha ((h.and g).mono fun _ hg => hg.1.1.trans hg.2.2))

theorem TwoSided.leading {p q a : ℝ} (h : TwoSided d p) (ha : 0 < a)
    (ht : Tendsto (fun x : ℝ => d x / x^q) (𝓝[>] 0) (𝓝 a)) : q = p := by
  apply TwoSided.unique _ h
  refine ⟨a/2,2*a,half_pos ha,by positivity,?_⟩
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [hp,ht.eventually_const_lt (half_lt_self ha),
    ht.eventually_lt_const (show a < 2*a by linarith)] with x hx hl hu
  exact ⟨((lt_div_iff₀ (Real.rpow_pos_of_pos hx q)).mp hl).le,
    ((div_lt_iff₀ (Real.rpow_pos_of_pos hx q)).mp hu).le⟩

end Separation
