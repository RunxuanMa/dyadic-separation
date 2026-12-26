import Separation.Coefficient

/-! A single configuration on the right trace. No global optimality
hypothesis is used. This proof specializes the comparison and extraction
arguments of Separation.Comparison and Separation.Coefficient. -/
noncomputable section
namespace Separation.Geometry.Fourth
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}


def gap (T : Finset (V × V)) (x y : V → E) := score T x - score T y

def Descent (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) (x : V → E) :=
  ∀ v, Cone (A x) (B n) (pairs (active x n b s)) (walls (active x n b s)) v →
    v ≠ 0 → gradient T x v < 0

def nearLoss (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ)
    (x : V → E) (R : ℝ) (h : ℝ) :=
  score T x - maximumScore T (Level n b s h ∩ Metric.closedBall x R)

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma distinct (ht : PairList T) (hs : 0 < s) (hx : x ∈ Trace n b s) :
    ∀ e ∈ T, x e.1 ≠ x e.2 := by
  intro e he h
  have hh := (show RealFeas n b s x 0 from trace_subset_level n b s hx).1 _ _ (ht.proper e he)
  rw [h,sub_self,norm_zero] at hh
  linarith


private lemma sharp (ht : PairList T) (hs : 0 < s) (hx : x ∈ Trace n b s)
    (hneg : Descent T n b s x) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z, ‖z‖ < δ →
      Feasible (A x) D (B n) (pairs (active x n b s)) (walls (active x n b s)) z 0 →
      c * ‖z‖ ≤ gap T x (x+z) := by
  simpa [shift,gap] using Contact.sharpness D hneg (Distance.derivative (distinct ht hs hx))

private lemma rate (ht : PairList T) (hs : 0 < s) (hx : x ∈ Trace n b s)
    (hneg : Descent T n b s x)
    (ha : (pairs (active x n b s)).Nonempty) (ho : K ∈ 𝓝 x) :
    LocalRate (fun y h => RealFeas n b s y h ∧ y ∈ K) (gap T x) x (rounds n b s x) := by
  obtain ⟨hp,he⟩ := (mem_trace_iff x n b s).mp hx
  obtain ⟨a,ha',hh⟩ := Metric.mem_nhds_iff.mp ho
  obtain ⟨δ,hδ,chart⟩ := local_chart x n b s hp
  refine (exactOrder_of_empty_core x n (active x n b s) ha he).transfer ?_
    (sharp ht hs hx hneg) ?_
  · refine ⟨min a δ,by positivity,?_⟩
    intro z h hz hh' hl
    have hm : x+z ∈ K := hh (by simpa [Metric.mem_ball,dist_eq_norm] using (lt_min_iff.mp hz).1)
    exact (chart z h (lt_min_iff.mp hz).2 hh' (lt_min_iff.mp hl).2).trans (and_iff_left hm).symm
  obtain ⟨L,hL,c,hc',hl⟩ := Contact.score_lipschitz (Distance.derivative (distinct ht hs hx))
  refine ⟨L,hL,c,hc',fun z hz => ?_⟩
  simpa [shift,gap] using (le_abs_self _).trans (hl z hz)

omit [FiniteDimensional ℝ E] in
/-- Every jet bounds every subsequential normalized minimum from above. -/
private lemma boundJet (ht : PairList T) (hs : 0 < s)
    (hv : Value (fun y h => RealFeas n b s y h ∧ y ∈ K) (gap T x) d)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) {a : ℝ}
    (ha : Tendsto (fun h => d h / h ^ exponent k) l (𝓝 a))
    (hx : x ∈ Trace n b s) (ho : K ∈ 𝓝 x) (hk : rounds n b s x = k)
    {v : V → E} (hj : jetAt n b s x v) : a ≤ -gradient T x v := by
  subst k
  by_contra! hlt
  let g := gradient T x
  have hcont : Continuous (fun c : ℝ => -g (c • v)) :=
    (g.continuous.comp (continuous_id.smul continuous_const)).neg
  have hn := (hcont.tendsto 1).eventually_lt_const (show -g ((1:ℝ) • v) < a by simpa using hlt)
  obtain ⟨c,hc,hce⟩ := ((show ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c from self_mem_nhdsWithin).and
    (hn.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨w,hw,f,hf,hfe⟩ := Jet.recover hj (compatible x) hc
    (show {y | -g y < a} ∈ 𝓝 (c • v) from (g.continuous.neg.tendsto _).eventually_lt_const hce)
  let k := rounds n b s x
  let t := fun h : ℝ => h ^ exponent k
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have htp : ∀ᶠ h in l, 0 < t h := hp.mono fun _ h => Real.rpow_pos_of_pos h _
  have ht0 := (pow_tends_zero (exp_pos k)).mono_left hl
  have ht' := (positive_root k).mono_left hl
  have hf' := hf.comp ht'
  have hz : Tendsto (fun h => t h • f (t h)) l (𝓝 0) := by simpa using ht0.smul hf'
  have hy : Tendsto (fun h => x + t h • f (t h)) l (𝓝 x) := by simpa using hz.const_add x
  have hd := loss_limit (Distance.derivative (distinct ht hs hx)) ht0 htp hf'
  obtain ⟨δ,hδ,chart⟩ := local_chart x n b s (trace_subset_level n b s hx)
  apply (not_le.mpr (show -g w < a from hw))
  apply le_of_tendsto_of_tendsto ha hd
  have hh : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  filter_upwards [hp,htp,hz.norm.eventually_lt_const (by simpa using hδ : ‖(0:V → E)‖ < δ),
    ht'.eventually hfe,hh.eventually_lt_const hδ,hy.eventually ho,hv.filter_mono hl]
    with h hh' hp' hn' he hδ' hK hval
  have hm := (chart _ h hn' hh'.le hδ').mp (by rw [root_pow hh'.le] at he; exact he)
  apply div_le_div_of_nonneg_right _ hp'.le
  simpa only [Function.comp_apply,shift_zero,shift,cost,add_zero] using hval.2 _ ⟨hm,hK⟩


private lemma along (ht : PairList T) (hs : 0 < s) (hx : x ∈ Trace n b s)
    (ho : K ∈ 𝓝 x)
    (hv : Value (fun y h => RealFeas n b s y h ∧ y ∈ K) (gap T x) d)
    (hr : TwoSided d (exponent (rounds n b s x)))
    (u : Ultrafilter ℝ) (hl : (u : Filter ℝ) ≤ 𝓝[>] 0)
    {c δ ρ : ℝ} (hc' : 0 < c) (hρ : 0 < ρ)
    (hsharp : ∀ z, ‖z‖ < δ →
      Feasible (A x) D (B n) (pairs (active x n b s)) (walls (active x n b s)) z 0 →
      c * ‖z‖ ≤ gap T x (x+z))
    (chart : ∀ z h, ‖z‖ < ρ → 0 ≤ h → h < ρ →
      (Feasible (A x) D (B n) (pairs (active x n b s)) (walls (active x n b s)) z h ↔
       RealFeas n b s (x+z) h))
    (smallK : ∀ y ∈ K, ‖y-x‖ < δ ∧ ‖y-x‖ < ρ) :
    ∃ a, IsLeast {q | ∃ v, jetAt n b s x v ∧ -gradient T x v = q} a ∧
      Tendsto (fun h => d h / h ^ exponent (rounds n b s x)) (u : Filter ℝ) (𝓝 a) := by
  let l := (u : Filter ℝ)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have hh : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  obtain ⟨y,hy⟩ := selectEventually ((hv.filter_mono hl).mono fun _ h => h.1)
  obtain ⟨_,M,_,_,bounds⟩ := hr
  let z := fun h => y h - x
  have sm : ∀ᶠ h in l, ‖z h‖ < δ ∧ ‖z h‖ < ρ :=
    hy.mono fun _ hu => smallK _ hu.1.2
  let m := rounds n b s x
  let r := fun h : ℝ => h ^ exponent m
  let f := fun h => (r h)⁻¹ • z h
  have hp' : ∀ᶠ h in l, 0 < r h := hp.mono fun _ h => Real.rpow_pos_of_pos h _
  have eq (h : ℝ) (h0 : 0 < r h) : r h • f h = z h := smul_inv_smul₀ h0.ne' _
  have hcore := ((mem_trace_iff x n b s).mp hx).2
  have feas : ∀ᶠ h in l, Feasible (A x) D (B n) (pairs (active x n b s))
      (walls (active x n b s)) (z h) h := by
    filter_upwards [sm.mono (fun _ h => h.2),hp,hh.eventually_lt_const hρ,hy] with h h1 h2 h3 h4
    exact (chart _ h h1 h2.le h3).mpr (by simpa [z] using h4.1.1)
  have hb : ∀ᶠ h in l, ‖f h‖ ≤ M/c := by
    filter_upwards [sm.mono (fun _ h => h.1),feas,hp,hp',hy,bounds.filter_mono hl] with h h1 h2 h3 h4 h5 h6
    have h7 := hsharp (z h) h1 ⟨fun i hi => h3.le.trans (h2.1 i hi),h2.2⟩
    rw [show x + z h = y h by simp [z],h5.2,← eq h h4,norm_smul,Real.norm_of_nonneg h4.le] at h7
    rw [le_div_iff₀ hc',← mul_le_mul_iff_left₀ h4]
    exact (by ring_nf at h7 ⊢; linarith [show d h ≤ M * r h from h6.2])
  obtain ⟨v,hf⟩ := ultraLimit (u := u) hb
  have hch := chain_of_openStop x n (active x n b s)
    ((openStop_iff_core_empty (model x n) _).mpr hcore)
  have ht0 := (pow_tends_zero (exp_pos m)).mono_left hl
  have hj : jetAt n b s x v := by
    apply hch.extract (compatible x) ht0 hp' hf
    filter_upwards [hp,hp',feas] with h h1 h2 h3
    erw [root_pow h1.le m,eq h h2]
    exact h3
  have hlim : Tendsto (fun h => d h / r h) l (𝓝 (-gradient T x v)) := by
    refine (loss_limit (Distance.derivative (distinct ht hs hx)) ht0 hp' hf).congr' ?_
    filter_upwards [hp',hy] with h h1 h2
    change (shift T x 0 - shift T x (r h • f h)) / r h = _
    rw [eq h h1,← h2.2,shift_zero]
    simp [shift,z,gap]
  refine ⟨_,⟨⟨v,hj,rfl⟩,?_⟩,hlim⟩
  rintro _ ⟨w,hw,rfl⟩
  exact boundJet ht hs hv hl hlim hx ho rfl hw

/-- The leading coefficient on every sufficiently small ball, at a sharp
right-trace point that need not maximize the score on the right trace. -/
theorem sharpCoefficient (ht : PairList T) (hs : 0 < s) (hx : x ∈ Trace n b s)
    (hneg : Descent T n b s x)
    (ha : (pairs (active x n b s)).Nonempty) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∃ a, 0 < a ∧
      IsLeast {q | ∃ v, jetAt n b s x v ∧ -gradient T x v = q} a ∧
      Tendsto (fun h => nearLoss T n b s x R h /
        h ^ exponent (rounds n b s x)) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨c,hc,δ,hδ,lower⟩ := sharp ht hs hx hneg
  obtain ⟨ρ,hρ,chart⟩ := local_chart x n b s (trace_subset_level n b s hx)
  obtain ⟨a,ha',η,hη,hlow⟩ := (rate ht hs hx hneg ha (univ_mem : univ ∈ 𝓝 x)).1
  have ht0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hp,ht0.eventually_lt_const hδ,ht0.eventually_lt_const hρ,
      ht0.eventually_lt_const hη] with R hR hd he hu
  let K := Metric.closedBall x R
  have ho : K ∈ 𝓝 x := Metric.closedBall_mem_nhds _ hR
  have small (y) (hy : y ∈ K) : ‖y-x‖ ≤ R := by
    simpa [K,Metric.mem_closedBall,dist_eq_norm] using hy
  obtain ⟨M,hM,hupper⟩ := (rate ht hs hx hneg ha ho).2
  have hv : Value (fun y h => RealFeas n b s y h ∧ y ∈ K) (gap T x)
      (nearLoss T n b s x R) := by
    filter_upwards [hupper] with h hne
    obtain ⟨y,hy,_⟩ := hne
    have hch := (isCompact_closedBall x R).inter_left (isClosed_level n b s h)
    obtain ⟨⟨z,hz,hz'⟩,hub⟩ := attained T hch ⟨y,hy⟩
    exact ⟨⟨z,hz,congrArg (_ - ·) hz'⟩,fun w hw => sub_le_sub_left (hub w hw) _⟩
  have hr : TwoSided (nearLoss T n b s x R) (exponent (rounds n b s x)) := by
    refine ⟨a,M,ha',hM,?_⟩
    filter_upwards [hp,ht0.eventually_lt_const hη,hv,hupper] with h hh hh' hval htest
    obtain ⟨y,hy,hy'⟩ := hval.1
    obtain ⟨w,hw,hw'⟩ := htest
    exact ⟨(hlow y ((Metric.mem_closedBall.mp hy.2).trans_lt hu) h hh hh'
      ⟨hy.1,mem_univ _⟩).trans hy'.le,(hval.2 w hw).trans hw'⟩
  have all (u : Ultrafilter ℝ) (hl : (u : Filter ℝ) ≤ 𝓝[>] 0) :=
    along ht hs hx ho hv hr u hl hc hρ lower chart
      (fun y hy => ⟨(small y hy).trans_lt hd,(small y hy).trans_lt he⟩)
  obtain ⟨a,ha,_⟩ := all _ (Ultrafilter.of_le _)
  have hlim : Tendsto (fun h => nearLoss T n b s x R h / h ^ exponent (rounds n b s x))
      (𝓝[>] 0) (𝓝 a) := by
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    obtain ⟨b,hb,hl⟩ := all u hu
    rwa [ha.unique hb]
  exact ⟨a,hr.coefficient_pos hlim,ha,hlim⟩


/-- Ordinary spacing, for any number of points and any bounded cell. -/
theorem sharpFourth (ht : PairList T) (hs : 0 < s) (hx : x ∈ Trace n b (s^2))
    (hneg : Descent T n b (s^2) x) (ha : (pairs (active x n b (s^2))).Nonempty)
    (hr : rounds n b (s^2) x = 2) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∃ a, 0 < a ∧
      IsLeast {q | ∃ v, jetAt n b (s^2) x v ∧ -gradient T x v = q} a ∧
      Tendsto (fun h => nearLoss T n b (s^2) x R (2*s*h+h^2) /
        h ^ (1/4 : ℝ)) (𝓝[>] 0) (𝓝 (a * (2*s) ^ (1/4 : ℝ))) := by
  filter_upwards [sharpCoefficient ht (sq_pos_of_pos hs) hx hneg ha] with R hR
  obtain ⟨a,hp,hm,hl⟩ := hR
  rw [hr] at hl
  refine ⟨a,hp,hm,?_⟩
  simpa [exponent] using distance_limit hs (exp_pos 2) hl

end Separation.Geometry.Fourth
