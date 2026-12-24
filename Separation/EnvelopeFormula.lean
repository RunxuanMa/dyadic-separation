import Separation.Clusters
import Separation.Dimension

/-! # Global sharpness, finite maximizing sets and the ordinary-parameter envelope -/
noncomputable section
namespace Separation
open Filter Topology Set

/-- A finite subcover gives both the complete finite set of maximizers
and a uniform sharpness constant. -/
lemma finite_sharp {X : Type*} [MetricSpace X] {K : Set X} {f : X → ℝ} {M : ℝ}
    (hc : IsCompact K) (hf : Continuous f) (hx : ∃ x ∈ K, f x = M)
    (hu : ∀ y ∈ K, f y ≤ M) (hs : ∀ x ∈ K, f x = M →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ y in 𝓝 x, y ∈ K → c * dist y x ≤ M - f y) :
    {x ∈ K | f x = M}.Finite ∧ ∃ c : ℝ, 0 < c ∧ ∀ y ∈ K,
      c * Metric.infDist y {x ∈ K | f x = M} ≤ M - f y := by
  classical
  obtain ⟨w,hw,hw'⟩ := hx
  have h (x) (h : x ∈ K) : ∃ z c, z ∈ K ∧ f z = M ∧ 0 < c ∧
      ∀ᶠ y in 𝓝 x, y ∈ K → c * dist y z ≤ M - f y := by
    rcases (hu x h).eq_or_lt with he|he
    · obtain ⟨c,hc,hc'⟩ := hs x h he
      exact ⟨x,c,h,he,hc,hc'⟩
    let c := (M-f x) / (dist x w+1)
    have hpos : 0 < c := div_pos (sub_pos.mpr he) (by positivity)
    refine ⟨w,c,hw,hw',hpos,?_⟩
    have hlt : c * dist x w < M - f x :=
      (mul_lt_mul_of_pos_left (lt_add_one _) hpos).trans_eq
        (div_mul_cancel₀ _ (by positivity))
    have hd : Tendsto (fun y => c * dist y w) (𝓝 x) (𝓝 (c * dist x w)) :=
      (continuous_const.mul (continuous_id.dist continuous_const)).tendsto x
    exact (hd.eventually_lt ((hf.tendsto x).const_sub M) hlt).mono fun _ h _ => h.le
  haveI : Nonempty X := ⟨w⟩
  choose! z c hz he hp hh using h
  let U := fun x => {y | y ∈ K → c x * dist y (z x) ≤ M - f y}
  obtain ⟨t,ht,hcov⟩ := hc.elim_nhds_subcover U hh
  obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hcov hw)
  obtain ⟨j,hj,hmin⟩ := t.exists_min_image c ⟨i,hi⟩
  have hpos := hp j (ht j hj)
  have pointwise (y) (hy : y ∈ K) : ∃ i ∈ t, c j * dist y (z i) ≤ M - f y := by
    obtain ⟨k,hk,hb⟩ := mem_iUnion₂.mp (hcov hy)
    exact ⟨k,hk,(mul_le_mul_of_nonneg_right (hmin k hk) dist_nonneg).trans (hb hy)⟩
  constructor
  · apply (t.finite_toSet.image z).subset
    rintro x ⟨h1,h2⟩
    obtain ⟨a,ha,h3⟩ := pointwise x h1
    rw [h2,sub_self] at h3
    exact ⟨a,ha,(dist_le_zero.mp (nonpos_of_mul_nonpos_right h3 hpos)).symm⟩
  refine ⟨c j,hpos,?_⟩
  intro y hy
  obtain ⟨a,ha,h3⟩ := pointwise y hy
  exact (mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem
    (show z a ∈ {x ∈ K | f x = M} from ⟨hz a (ht a ha),he a (ht a ha)⟩)) hpos.le).trans h3

namespace Geometry
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}

theorem old_sharpness (H : LeftData T n b s) :
    {x | Old T n b s x}.Finite ∧ ∃ c : ℝ, 0 < c ∧ ∀ y ∈ levelAt n b s,
      c * Metric.infDist y {x | Old T n b s x} ≤ best T n b s - score T y := by
  have hc : IsCompact (levelAt (V := V) n b s) :=
    H.compact.of_isClosed_subset (isClosed_level n b (s^2) 0) (level_subset_zero s)
  obtain ⟨ha,hb⟩ := attained T hc H.room
  apply finite_sharp hc (score_continuous T) ha hb
  intro x hx h
  have ho : Old T n b s x := ⟨hx,h⟩
  obtain ⟨c,hc,δ,hδ,he⟩ := sharpness_of_max (T := T) (P := x) (s := s^2) hx H.wide
    (H.sep ho) H.list.existsPair H.list.covers
    ⟨1,one_pos,fun z _ hfe => (H.max (r := s) hfe).trans ho.2.ge⟩
  refine ⟨c,hc,Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩⟩
  intro y hy hm
  rw [dist_eq_norm] at hy ⊢
  simpa only [add_sub_cancel,h] using he (y-x) hy (by rwa [add_sub_cancel])

theorem trace_sharpness (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b s 0)) (hn : (Trace (V := V) n b s).Nonempty) :
    (Winners T n b s).Finite ∧ ∃ c : ℝ, 0 < c ∧ ∀ y ∈ Trace n b s,
      c * Metric.infDist y (Winners T n b s) ≤ maximumScore T (Trace n b s) - score T y := by
  have ht' := isCompact_trace n b s hc
  obtain ⟨ha,hb⟩ := attained T ht' hn
  apply finite_sharp ht' (score_continuous T) ha hb
  intro x hx h
  obtain ⟨c,hc',δ,hδ,he⟩ := sharpWinner ht hw hs hc (x := x) ⟨hx,h⟩
  refine ⟨c,hc',Metric.eventually_nhds_iff.mpr ⟨δ,hδ,?_⟩⟩
  intro y hy hm
  rw [dist_eq_norm] at hy ⊢
  have he' := he (y-x) hy (active_of_real x n b s
    (by rw [add_sub_cancel]; exact trace_subset_level n b s hm))
  simpa only [add_sub_cancel,cost] using he'

def jump (T : Finset (V × V)) (n : F → E) (b : F → ℝ) (s : ℝ) :=
  best T n b s - maximumScore T (Trace n b (s^2))

omit [Fintype F] [Fintype V] [FiniteDimensional ℝ E] in
lemma right_identity (h : ℝ) :
    best T n b s - best T n b (s+h) - jump T n b s = rightLoss T n b s h := by
  have eq : levelAt (V := V) n b (s+h) = Level n b (s^2) (2*s*h+h^2) := by
    ext x
    simp only [levelAt,Level,Set.mem_setOf_eq,RealFeas,add_zero]
    rw [show (s+h)^2 = s^2 + (2*s*h+h^2) by ring]
  rw [jump,sub_sub_sub_cancel_left,rightLoss,deficit,best,eq]

/-- Paper II, right-hand classification including the jump. No expansion
or nonzero-limit assumption enters either branch. -/
theorem right_expansion (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hc : IsCompact (Level (V := V) n b (s^2) 0))
    (hroom : ∃ x : V → E, ∃ u, 0 < u ∧ RealFeas n b (s^2) x u) :
    (∀ᶠ h : ℝ in 𝓝[>] 0, best T n b s - best T n b (s+h) = jump T n b s) ∨
    (∃ a : ℝ, 0 < a ∧ IsLeast (jetCosts T n b (s^2) Set.univ (bestDepth T n b (s^2))) a ∧
      bestDepth T n b (s^2) ≤ Nat.card V - 1 ∧
      Tendsto (fun h => (best T n b s - best T n b (s+h) - jump T n b s) /
        h ^ exponent (bestDepth T n b (s^2))) (𝓝[>] 0)
        (𝓝 (a * (2*s) ^ exponent (bestDepth T n b (s^2))))) := by
  by_cases hact : ∀ x ∈ Winners T n b (s^2), (pairs (active x n b (s^2))).Nonempty
  · obtain ⟨a,hp,ha,hl⟩ := finiteCoefficient ht hw hs hc hroom hact
    refine .inr ⟨a,hp,ha,(squared_dyadic ht hw (sq_pos_of_pos hs) hc hroom hact).1,?_⟩
    simp_rw [right_identity]
    exact hl
  push_neg at hact
  obtain ⟨x,hx,hne⟩ := hact
  left
  filter_upwards [(squared_increment_tendsto hs).eventually (slack_plateau T n b _ hc hx hne)]
    with h hh
  rw [← sub_eq_zero,right_identity]
  exact hh


def activeRows (x : V → E) (n : F → E) (b : F → ℝ) (s : ℝ) :=
  LinearMap.pi (fun e : ↥(pairs (active x n b s)) ⊕ ↥(walls (active x n b s)) =>
    Sum.elim (fun i => (A x i.val).toLinearMap) (fun j => (B n j.val).toLinearMap) e)

omit [FiniteDimensional ℝ E] in
/-- The active rows at any positive-spacing local maximum have full rank. -/
theorem active_rank (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hx : RealFeas n b s x 0)
    (hmax : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      RealFeas n b s (x+z) 0 → score T (x+z) ≤ score T x) :
    Function.Injective (activeRows x n b s) := by
  obtain ⟨r,hr,hm⟩ := hmax
  obtain ⟨δ,hδ,hc⟩ := local_chart x n b s hx
  have hsep : ∀ e ∈ T, x e.1 ≠ x e.2 := by
    intro e he h
    have h1 := hx.1 _ _ (ht.proper e he)
    rw [h,sub_self,norm_zero] at h1
    linarith
  have hn := negative_of_max hx hw hsep ht.existsPair ht.covers
    ⟨min δ r,by positivity,fun z hz hf => hm z (lt_min_iff.mp hz).2
      ((hc z 0 (lt_min_iff.mp hz).1 le_rfl hδ).mp hf)⟩
  have cone (v) (h : activeRows x n b s v = 0) :
      Cone (A x) (B n) (pairs (active x n b s)) (walls (active x n b s)) v :=
    ⟨fun i hi => (show A x i v = 0 from congrFun h (.inl ⟨i,hi⟩)).ge,
     fun j hj => (show B n j v = 0 from congrFun h (.inr ⟨j,hj⟩)).ge⟩
  intro v w he
  by_contra h
  have h1 := hn (v-w) (cone _ (by rw [map_sub,he,sub_self])) (sub_ne_zero.mpr h)
  have h2 := hn (w-v) (cone _ (by rw [map_sub,he,sub_self])) (sub_ne_zero.mpr (Ne.symm h))
  rw [map_sub] at h1 h2
  linarith

theorem rank_dimension (ht : PairList T) (hw : Wide n b) (hs : 0 < s)
    (hx : RealFeas n b s x 0)
    (hmax : ∃ δ : ℝ, 0 < δ ∧ ∀ z : V → E, ‖z‖ < δ →
      RealFeas n b s (x+z) 0 → score T (x+z) ≤ score T x) :
    Module.finrank ℝ (LinearMap.range (activeRows x n b s)) =
      Fintype.card V * Module.finrank ℝ E := by
  rw [LinearMap.finrank_range_of_inj (active_rank ht hw hs hx hmax),Module.finrank_pi_fintype]
  simp

end Geometry

namespace Path
/-- The complete sharp family in ordinary separation, with no geometric,
combinatorial or analytic estimates as premises. -/
theorem all_depths {d : ℕ} (hd : 2 ≤ d) :
    ((0 : Space d) ∈ poly d ∧ Module.finrank ℝ (Submodule.span ℝ (poly d)) = d) ∧
    (Set.extremePoints ℝ (poly d)).ncard = d+2 ∧
    (∃ η : ℝ, 0 < η ∧ ∀ s ∈ Set.Icc (0:ℝ) (1+η), Optimal s (branch d s)) ∧
    (∀ s ∈ Set.Icc (0:ℝ) 1, optimum d s = optimum d 1) ∧
    Tendsto (fun h => (optimum d 1 - optimum d (1+h)) / h ^ ((1/2 : ℝ)^d))
      (𝓝[>] 0) (𝓝 (Family.gradient d * (2 : ℝ) ^ (1 - (1/2 : ℝ)^d))) :=
  ⟨dimension hd,vertex_count hd,global_optimality hd,
    fun _ hs => (plateau_optimal hd hs.2).value.trans (plateau_optimal hd le_rfl).value.symm,
    optimum_coefficient hd⟩

end Path
end Separation
