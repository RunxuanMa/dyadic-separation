import Separation.Recovery
import Separation.Limits

noncomputable section
namespace Separation
open Filter Topology Set

/-- Taylor expansion with varying bounded directions. -/
theorem loss_limit {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter α} {f : E → ℝ} {g : E →L[ℝ] ℝ} {t : α → ℝ} {z : α → E} {v : E}
    (hd : HasFDerivAt f g 0) (ht : Tendsto t l (𝓝 0)) (hp : ∀ᶠ a in l, 0 < t a)
    (hz : Tendsto z l (𝓝 v)) :
    Tendsto (fun a => (f 0 - f (t a • z a)) / t a) l (𝓝 (-g v)) := by
  have h : Tendsto (fun a => t a • z a) l (𝓝 0) := by simpa using ht.smul hz
  have hO : Asymptotics.IsBigO l (fun a => t a • z a) t := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖v‖+1,?_⟩
    filter_upwards [hz.norm.eventually_lt_const (lt_add_one _)] with a ha
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right ha.le (norm_nonneg _)
  have he := ((((hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).comp_tendsto h).trans_isBigO
    hO).tendsto_div_nhds_zero).neg.sub (g.continuous.continuousAt.tendsto.comp hz)
  rw [neg_zero,zero_sub] at he
  refine he.congr' ?_
  filter_upwards [hp] with a ha
  simp only [Function.comp_apply,zero_add,map_smul,smul_eq_mul]
  field_simp
  ring

theorem positive_root (k : ℕ) :
    Tendsto (fun h : ℝ => h ^ exponent k) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨pow_tends_zero (exp_pos k),
    (show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono
      fun _ h => Real.rpow_pos_of_pos h _⟩

namespace Geometry
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

def cost (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) (y : V → E) :=
  maximumScore T (Trace n b s) - score T y

def jetAt (n : F → E) (b : F → ℝ) (s : ℝ) (x v : V → E) :=
  Jet (A x) D (B n) (pairs (active x n b s)) (walls (active x n b s)) (rounds n b s x) v

def jetCosts (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ)
    (K : Set (V → E)) (k : ℕ) : Set ℝ :=
  {a | ∃ x ∈ Winners T n b s, x ∈ K ∧ rounds n b s x = k ∧
    ∃ v, jetAt n b s x v ∧ -gradient T x v = a}

omit [Fintype V] [Fintype F] [FiniteDimensional ℝ E] in
lemma separated (ht : PairList T) (hs : 0 < s) (hx : x ∈ Winners T n b s) :
    ∀ e ∈ T, x e.1 ≠ x e.2 := by
  intro e he h
  have hh := (show RealFeas n b s x 0 from trace_subset_level n b s hx.1).1 _ _ (ht.proper e he)
  rw [h,sub_self,norm_zero] at hh
  linarith

lemma sharpWinner (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0)) (hx : x ∈ Winners T n b s) :
    ∃ c : ℝ, 0 < c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ z, ‖z‖ < δ →
      Feasible (A x) D (B n) (pairs (active x n b s)) (walls (active x n b s)) z 0 →
      c * ‖z‖ ≤ cost T n b s (x+z) := by
  have hp := (mem_trace_iff x n b s).mp hx.1
  have hdis := separated ht hs hx
  have hneg := negative_of_max hp.1 hw hdis ht.existsPair ht.covers (trace_local_max T n b s hc hx)
  simpa [shift,hx.2,cost] using Contact.sharpness D hneg (Distance.derivative hdis)

lemma restrictedRate (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0)) (hx : x ∈ Winners T n b s)
    (ha : (pairs (active x n b s)).Nonempty) (ho : K ∈ 𝓝 x) :
    LocalRate (fun y h => RealFeas n b s y h ∧ y ∈ K) (cost T n b s) x (rounds n b s x) := by
  obtain ⟨hp,he⟩ := (mem_trace_iff x n b s).mp hx.1
  obtain ⟨a,ha',hh⟩ := Metric.mem_nhds_iff.mp ho
  obtain ⟨δ,hδ,chart⟩ := local_chart x n b s hp
  refine (exactOrder_of_empty_core x n (active x n b s) ha he).transfer ?_
    (sharpWinner ht hw hs hc hx) ?_
  · refine ⟨min a δ,by positivity,?_⟩
    intro z h hz hh' hl
    have hm : x+z ∈ K := hh (by simpa [Metric.mem_ball,dist_eq_norm] using (lt_min_iff.mp hz).1)
    exact (chart z h (lt_min_iff.mp hz).2 hh' (lt_min_iff.mp hl).2).trans (and_iff_left hm).symm
  obtain ⟨L,hL,c,hc',hl⟩ := Contact.score_lipschitz (Distance.derivative (separated ht hs hx))
  refine ⟨L,hL,c,hc',fun z hz => ?_⟩
  simpa [shift,hx.2,cost] using (le_abs_self _).trans (hl z hz)

omit [FiniteDimensional ℝ E] in
/-- Every jet bounds every subsequential normalized minimum from above. -/
lemma compareJet (ht : PairList T) (hs : 0 < s)
    (hv : Value (fun y h => RealFeas n b s y h ∧ y ∈ K) (cost T n b s) d)
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[>] 0) {a : ℝ}
    (ha : Tendsto (fun h => d h / h ^ exponent k) l (𝓝 a))
    (hx : x ∈ Winners T n b s) (ho : K ∈ 𝓝 x) (hk : rounds n b s x = k)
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
  have hd := loss_limit (Distance.derivative (separated ht hs hx)) ht0 htp hf'
  obtain ⟨δ,hδ,chart⟩ := local_chart x n b s (trace_subset_level n b s hx.1)
  apply (not_le.mpr (show -g w < a from hw))
  apply le_of_tendsto_of_tendsto ha hd
  have hh : Tendsto (fun h : ℝ => h) l (𝓝 0) := tendsto_id.mono_left (hl.trans nhdsWithin_le_nhds)
  filter_upwards [hp,htp,hz.norm.eventually_lt_const (by simpa using hδ : ‖(0:V → E)‖ < δ),
    ht'.eventually hfe,hh.eventually_lt_const hδ,hy.eventually ho,hv.filter_mono hl]
    with h hh' hp' hn' he hδ' hK hval
  have hm := (chart _ h hn' hh'.le hδ').mp (by rw [root_pow hh'.le] at he; exact he)
  apply div_le_div_of_nonneg_right _ hp'.le
  simpa only [Function.comp_apply,shift_zero,hx.2,shift,cost,add_zero] using hval.2 _ ⟨hm,hK⟩

end Geometry
end Separation
