import Separation.Comparison

/-! # Attained local and global coefficients, without expansion hypotheses -/
noncomputable section
namespace Separation
open Filter Topology Set

lemma selectEventually {α β : Type*} [Nonempty β] {l : Filter α} {P : α → β → Prop}
    (h : ∀ᶠ a in l, ∃ b, P a b) : ∃ f : α → β, ∀ᶠ a in l, P a (f a) := by
  obtain ⟨s,hs,hh⟩ := eventually_iff_exists_mem.mp h
  choose! f hf using hh
  exact ⟨f, eventually_iff_exists_mem.mpr ⟨s,hs,hf⟩⟩

lemma compactLimit {α E : Type*} [TopologicalSpace E] {u : Ultrafilter α}
    {y : α → E} {K : Set E} (hc : IsCompact K)
    (hy : ∀ᶠ a in (u : Filter α), y a ∈ K) :
    ∃ x ∈ K, Tendsto y (u : Filter α) (𝓝 x) := by
  have he : (u.map y : Filter E) ≤ 𝓟 K := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact mem_map.mpr hy
  obtain ⟨x,hx,h⟩ := hc.ultrafilter_le_nhds _ he
  exact ⟨x,hx,by rwa [Ultrafilter.coe_map] at h⟩

private lemma depthEq {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0)
    {k m : ℕ} {a b : ℝ} (ha : 0 < a) (hm : k ≤ m)
    (h : ∀ᶠ t in l, a * t ^ exponent m ≤ b * t ^ exponent k) : m = k := by
  by_contra hn
  have lt : exponent m < exponent k := by
    unfold exponent
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (lt_of_le_of_ne hm (Ne.symm hn))
  have he := ((pow_tends_zero (sub_pos.mpr lt)).mono_left hl).const_mul b
  rw [mul_zero] at he
  apply ha.not_ge
  apply ge_of_tendsto he
  have hp : ∀ᶠ t : ℝ in l, 0 < t := hl self_mem_nhdsWithin
  filter_upwards [h,hp] with t ht hp'
  rw [Real.rpow_sub hp',← mul_div_assoc,le_div_iff₀ (Real.rpow_pos_of_pos hp' _)]
  exact ht

namespace Geometry
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

private lemma along (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0)) (hK : IsClosed K)
    (hwins : ∀ x ∈ Winners T n b s, x ∈ K →
      (pairs (active x n b s)).Nonempty ∧ K ∈ 𝓝 x ∧ k ≤ rounds n b s x)
    (hv : Value (fun y h => RealFeas n b s y h ∧ y ∈ K) (cost T n b s) d)
    (hr : TwoSided d (exponent k)) (u : Ultrafilter ℝ) (hl : (u : Filter ℝ) ≤ 𝓝[>] 0) :
    ∃ a, IsLeast (jetCosts T n b s K k) a ∧
      Tendsto (fun h => d h / h ^ exponent k) (u : Filter ℝ) (𝓝 a) := by
  let l := (u : Filter ℝ)
  have hp : ∀ᶠ h : ℝ in l, 0 < h := hl self_mem_nhdsWithin
  have hh : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  obtain ⟨y,hy⟩ := selectEventually ((hv.filter_mono hl).mono fun _ h => h.1)
  obtain ⟨x,⟨hxt,hxK⟩,hyx⟩ := compactLimit ((isCompact_trace n b s hc).inter_right hK)
    (y := y) ((hp.and hy).mono fun h p => ⟨mem_trace_of_positive _ n b s p.1 p.2.1.1,p.2.1.2⟩)
  have hx : x ∈ Winners T n b s := by
    have hz := (hr.vanishes (exp_pos k)).mono_left hl
    have he := (tendsto_const_nhds (x := maximumScore T (Trace n b s))).sub
      ((score_continuous T).continuousAt.tendsto.comp hyx)
    exact ⟨hxt,(sub_eq_zero.mp (tendsto_nhds_unique (he.congr' (hy.mono fun _ h => h.2)) hz)).symm⟩
  obtain ⟨hact,_,hk⟩ := hwins x hx hxK
  obtain ⟨c,hc',δ,hδ,hsharp⟩ := sharpWinner ht hw hs hc hx
  obtain ⟨a,ha,η,hη,hlow⟩ := (winner_rate ht hw hs hc hx hact).1
  obtain ⟨_,M,_,_,bounds⟩ := hr
  let z := fun h => y h - x
  have hz : Tendsto z l (𝓝 0) := by simpa [z] using hyx.sub_const x
  have small (r : ℝ) (hr : 0 < r) : ∀ᶠ h in l, ‖z h‖ < r :=
    hz.norm.eventually_lt_const (by simpa using hr)
  have he : rounds n b s x = k := by
    apply depthEq (b := M) hl ha hk
    filter_upwards [small η hη,hp,hh.eventually_lt_const hη,hy,bounds.filter_mono hl]
      with h h1 h2 h3 h4 h5
    have h6 := hlow (y h) (by rw [dist_eq_norm];exact h1) h h2 h3 h4.1.1
    exact h6.trans (h4.2.le.trans h5.2)
  subst k
  let m := rounds n b s x
  let r := fun h : ℝ => h ^ exponent m
  let f := fun h => (r h)⁻¹ • z h
  have hp' : ∀ᶠ h in l, 0 < r h := hp.mono fun _ h => Real.rpow_pos_of_pos h _
  have eq (h : ℝ) (h0 : 0 < r h) : r h • f h = z h := smul_inv_smul₀ h0.ne' _
  obtain ⟨hpX,hcore⟩ := (mem_trace_iff x n b s).mp hx.1
  obtain ⟨ρ,hρ,chart⟩ := local_chart x n b s hpX
  have feas : ∀ᶠ h in l, Feasible (A x) D (B n) (pairs (active x n b s))
      (walls (active x n b s)) (z h) h := by
    filter_upwards [small ρ hρ,hp,hh.eventually_lt_const hρ,hy] with h h1 h2 h3 h4
    exact (chart _ h h1 h2.le h3).mpr (by simpa [z] using h4.1.1)
  have hb : ∀ᶠ h in l, ‖f h‖ ≤ M/c := by
    filter_upwards [small δ hδ,feas,hp,hp',hy,bounds.filter_mono hl] with h h1 h2 h3 h4 h5 h6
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
    refine (loss_limit (Distance.derivative (separated ht hs hx)) ht0 hp' hf).congr' ?_
    filter_upwards [hp',hy] with h h1 h2
    change (shift T x 0 - shift T x (r h • f h)) / r h = _
    rw [eq h h1,← h2.2,shift_zero,hx.2]
    simp [shift,z,cost]
  refine ⟨_,⟨⟨x,hx,hxK,rfl,v,hj,rfl⟩,?_⟩,hlim⟩
  rintro _ ⟨y,hy,hK',hk',w,hw',rfl⟩
  exact compareJet ht hs hv hl hlim hy (hwins y hy hK').2.1 hk' hw'


def restrictedLoss (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ)
    (K : Set (V → E)) (h : ℝ) :=
  maximumScore T (Trace n b s) - maximumScore T (Level n b s h ∩ K)

/-- A closed restriction can isolate a winner or include all winners. -/
theorem restrictedCoefficient (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0)) (hK : IsClosed K)
    (hwins : ∀ y ∈ Winners T n b s, y ∈ K →
      (pairs (active y n b s)).Nonempty ∧ K ∈ 𝓝 y ∧ k ≤ rounds n b s y)
    (hx : x ∈ Winners T n b s) (hxK : x ∈ K) (he : rounds n b s x = k) :
    ∃ a, 0 < a ∧ IsLeast (jetCosts T n b s K k) a ∧
      Tendsto (fun h => restrictedLoss T n b s K h / h ^ exponent k) (𝓝[>] 0) (𝓝 a) := by
  subst k
  let L := Trace (V := V) n b s ∩ K
  have compact : IsCompact L := (isCompact_trace n b s hc).inter_right hK
  have rates : ∀ y ∈ L, cost T n b s y = 0 →
      LocalRate (fun z h => RealFeas n b s z h ∧ z ∈ K) (cost T n b s) y (rounds n b s y) := by
    intro y hy hz
    have win : y ∈ Winners T n b s := ⟨hy.1,(sub_eq_zero.mp hz).symm⟩
    exact restrictedRate ht hw hs hc win (hwins y win hy.2).1 (hwins y win hy.2).2.1
  have hz : cost T n b s x = 0 := sub_eq_zero.mpr hx.2.symm
  have hv : Value (fun y h => RealFeas n b s y h ∧ y ∈ K) (cost T n b s)
      (restrictedLoss T n b s K) := by
    obtain ⟨_,_,hupper⟩ := (rates x ⟨hx.1,hxK⟩ hz).2
    have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
    filter_upwards [hp,hupper] with h hh hne
    obtain ⟨y,hy,_⟩ := hne
    have hch := compact.of_isClosed_subset ((isClosed_level n b s h).inter hK)
      (fun z p => ⟨mem_trace_of_positive z n b s hh p.1,p.2⟩)
    obtain ⟨⟨z,hz,he⟩,hub⟩ := attained T hch ⟨y,hy⟩
    exact ⟨⟨z,hz,congrArg (_ - ·) he⟩,fun w hp => sub_le_sub_left (hub w hp) _⟩
  have hr := global_order compact
    (fun y h hh hy => ⟨mem_trace_of_positive y n b s hh hy.1,hy.2⟩)
    (continuous_const.sub (score_continuous T))
    (fun y hy => sub_nonneg.mpr ((attained T (isCompact_trace n b s hc) ⟨x,hx.1⟩).2 y hy.1))
    hv (rounds n b s) rates (x₀ := x) ⟨hx.1,hxK⟩ hz
    (fun y hy hy' => (hwins y ⟨hy.1,(sub_eq_zero.mp hy').symm⟩ hy.2).2.2)
  have all := along ht hw hs hc hK hwins hv hr
  obtain ⟨a,ha,_⟩ := all _ (Ultrafilter.of_le _)
  have hlim : Tendsto (fun h => restrictedLoss T n b s K h / h ^ exponent (rounds n b s x))
      (𝓝[>] 0) (𝓝 a) := by
    apply (tendsto_iff_ultrafilter _ _ _).mpr
    intro u hu
    obtain ⟨b,hb,hl⟩ := all u hu
    rwa [ha.unique hb]
  exact ⟨a,hr.coefficient_pos hlim,ha,hlim⟩

/-- The minimum over first vectors at one trace winner is attained
and equals the normalized optimum on every sufficiently small closed ball. -/
theorem localCoefficient (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0)) (hx : x ∈ Winners T n b s)
    (ha : (pairs (active x n b s)).Nonempty) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a, 0 < a ∧
      IsLeast {q | ∃ v, jetAt n b s x v ∧ -gradient T x v = q} a ∧
      Tendsto (fun h => restrictedLoss T n b s (Metric.closedBall x r) h /
        h ^ exponent (rounds n b s x)) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨c,hc',δ,hδ,lower⟩ := sharpWinner ht hw hs hc hx
  obtain ⟨η,hη,chart⟩ := local_chart x n b s (trace_subset_level n b s hx.1)
  have ht0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  filter_upwards [hp,ht0.eventually_lt_const hδ,ht0.eventually_lt_const hη] with r hr hd he
  have uniq (y) (hy : y ∈ Winners T n b s) (hm : y ∈ Metric.closedBall x r) : y = x := by
    have h : ‖y-x‖ ≤ r := by simpa [Metric.mem_closedBall,dist_eq_norm] using hm
    have hh := lower (y-x) (h.trans_lt hd) ((chart _ 0 (h.trans_lt he) le_rfl hη).mpr
      (by rw [add_sub_cancel]; exact trace_subset_level n b s hy.1))
    rw [add_sub_cancel,cost,hy.2,sub_self] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hh hc') (norm_nonneg _)))
  have hm := Metric.mem_closedBall_self (x := x) hr.le
  obtain ⟨a,hpos,hl,hlim⟩ := restrictedCoefficient ht hw hs hc Metric.isClosed_closedBall
    (fun y hy h => by rw [uniq y hy h]; exact ⟨ha,Metric.closedBall_mem_nhds _ hr,le_rfl⟩) hx hm rfl
  refine ⟨a,hpos,⟨?_,?_⟩,hlim⟩
  · obtain ⟨y,hy,h,_,h'⟩ := hl.1
    rwa [uniq y hy h] at h'
  rintro _ ⟨v,hv,rfl⟩
  exact hl.2 ⟨x,hx,hm,rfl,v,hv,rfl⟩

/-- Global coefficient for squared increments. -/
theorem squaredCoefficient (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b s x u)
    (ha : ∀ x ∈ Winners T n b s, (pairs (active x n b s)).Nonempty) :
    ∃ a, 0 < a ∧ IsLeast (jetCosts T n b s univ (bestDepth T n b s)) a ∧
      Tendsto (fun h => deficit T n b s h / h ^ exponent (bestDepth T n b s)) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨x,hx,he⟩ := min_rounds T n b s hc hroom
  simpa [restrictedLoss,deficit] using restrictedCoefficient ht hw hs hc isClosed_univ
    (fun y hy _ => ⟨ha y hy,univ_mem,Nat.sInf_le (mem_image_of_mem _ hy)⟩) hx (mem_univ _) he

/-- Ordinary spacing. The factor converts the squared-parameter jet costs. -/
theorem finiteCoefficient (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u)
    (ha : ∀ x ∈ Winners T n b (s^2), (pairs (active x n b (s^2))).Nonempty) :
    ∃ a, 0 < a ∧ IsLeast (jetCosts T n b (s^2) univ (bestDepth T n b (s^2))) a ∧
      Tendsto (fun h => rightLoss T n b s h / h ^ exponent (bestDepth T n b (s^2)))
        (𝓝[>] 0) (𝓝 (a * (2*s) ^ exponent (bestDepth T n b (s^2)))) := by
  obtain ⟨a,hp,hm,hl⟩ := squaredCoefficient ht hw (sq_pos_of_pos hs) hc hroom ha
  exact ⟨a,hp,hm,distance_limit hs (exp_pos _) hl⟩

end Geometry
end Separation
