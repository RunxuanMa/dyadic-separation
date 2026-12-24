import Separation.LeftExpansion
import Mathlib.Analysis.Convex.Extreme

/-! # Rigidity of the zero-curvature case and the left plateau -/
noncomputable section
namespace Separation.Geometry
open scoped RealInnerProductSpace
open Deletion Filter Topology Set Distance Contact
variable {V F E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype V] [Fintype F] [FiniteDimensional ℝ E]
  {T : Finset (V × V)} {n : F → E} {b : F → ℝ} {s : ℝ} {x : V → E}
  {K : Set (V → E)} {d : ℝ → ℝ} {k : ℕ}


omit [FiniteDimensional ℝ E] in
lemma zero_motion (H : LeftData T n b s) (hx : Old T n b s x)
    (hq : IsGreatest (curvatures T n b s) 0) {v : V → E} (hv : Motion n b s x v)
    (hg : gradient T x v = 0) : v = 0 := by
  have hs := H.sep hx
  have hle : curvature T x v ≤ 0 := hq.2 ⟨x,v,hx,hv,hg,rfl⟩
  have hn (e) (he : e ∈ T) : D e x ≠ 0 := sub_ne_zero.mpr (hs e he)
  have nonneg (e) (he : e ∈ T) : 0 ≤ transverseSq (D e x) (D e v) / (2*‖D e x‖) := by
    rw [transverseSq_eq (hn e he)]
    positivity
  have hz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp
    (le_antisymm hle (Finset.sum_nonneg nonneg))
  have hall : ∀ i j, ∃ r : ℝ, v i - v j = r • (x i - x j) := by
    apply Parallel.of_orientations H.list.covers
    intro e he
    have h := hz e he
    rw [transverseSq_eq (hn e he),div_eq_zero_iff] at h
    have hp : 0 < 2 * ‖D e x‖ := mul_pos (by norm_num) (norm_pos_iff.mpr (hn e he))
    exact ⟨_,sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h.resolve_right hp.ne')))⟩
  have hom : ∃ r : ℝ, ∀ i j, v i-v j = r • (x i-x j) := by
    by_cases h : ∃ a b : V, ∀ i, i = a ∨ i = b
    · obtain ⟨a,b,h⟩ := h
      exact Parallel.two_labels h hall
    exact Parallel.homothety (noncollinear_of_max hx.1 H.wide hs H.list.existsPair H.list.covers
      (H.localMax hx) h) hall
  obtain ⟨r,hr⟩ := hom
  have he := gradient_homothety hs hr
  rw [hg] at he
  have h0 := (mul_eq_zero.mp he.symm).resolve_right (score_pos hs H.list.existsPair).ne'
  have hc : Cone (A x) (B n) (pairs (active x n b (s^2))) (walls (active x n b (s^2))) v := by
    refine ⟨fun i _ => ?_,hv.2⟩
    rw [A_apply,hr,h0,zero_smul,inner_zero_right,mul_zero]
  by_contra hv'
  exact (H.negative hx v hc hv').ne hg

omit [FiniteDimensional ℝ E] in
lemma strict_wall (H : LeftData T n b s) (hx : Old T n b s x)
    (ha : IsGreatest (derivatives T n b s) 0) (hq : IsGreatest (curvatures T n b s) 0)
    (v : V → E) (hv : ∀ j ∈ walls (active x n b (s^2)), 0 ≤ B n j v) (hn : v ≠ 0) :
    gradient T x v < 0 := by
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i ∈ pairs (active x n b (s^2)), -(2*s) ≤ A x i (t • v) := by
    apply (eventually_all_finset _).mpr
    intro i _
    have hl : -(2*s) < 0 * A x i v := by linarith [H.pos]
    filter_upwards [(ht.mul_const (A x i v)).eventually_const_lt hl] with t hh
    rw [map_smul,smul_eq_mul];exact hh.le
  obtain ⟨t,ht',he⟩ := (hp.and ev).exists
  have hm : Motion n b s x (t • v) := ⟨he,fun j hj => by
    rw [map_smul,smul_eq_mul];exact mul_nonneg ht'.le (hv j hj)⟩
  have hg : gradient T x (t • v) ≤ 0 := ha.2 ⟨x,_,hx,hm,rfl⟩
  have hg' := lt_of_le_of_ne hg (fun h => smul_ne_zero ht'.ne' hn (zero_motion H hx hq hm h))
  rw [map_smul,smul_eq_mul] at hg'
  exact neg_of_mul_neg_right hg' ht'.le

/-- If both coefficients vanish, a whole left interval has constant score. -/
theorem left_plateau (H : LeftData T n b s)
    (ha : IsGreatest (derivatives T n b s) 0) (hq : IsGreatest (curvatures T n b s) 0) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, gainLeft T n b s h = 0 := by
  obtain ⟨_,he⟩ := uniform_eventual (P := fun _ h => gainLeft T n b s h = 0)
    (l := 𝓝[>] 0) (fun _ _ _ _ h => h) (by
      intro u hu
      obtain ⟨x,v,f,hx,_,hf,hy⟩ := left_compact H u hu
      have hn : ∀ v, Cone (A x) (B n) ∅ (walls (active x n b (s^2))) v →
          v ≠ 0 → gradient T x v < 0 := fun v h => strict_wall H hx ha hq v h.2
      obtain ⟨c,hc,δ,hδ,hs⟩ := sharpness D hn (Distance.derivative (H.sep hx))
      have ht : Tendsto (fun h : ℝ => h) (u : Filter ℝ) (𝓝 0) :=
        tendsto_id.mono_left (hu.trans nhdsWithin_le_nhds)
      have hz : Tendsto (fun h => h • f h) (u : Filter ℝ) (𝓝 0) := by simpa using ht.smul hf
      have hp : ∀ᶠ h : ℝ in (u : Filter ℝ), 0 < h := hu self_mem_nhdsWithin
      refine ⟨0,?_⟩
      filter_upwards [hp,hy,hz.norm.eventually_lt_const (by simpa using hδ :
        ‖(0:V → E)‖ < δ)] with h hh he h1
      have hw := (relaxed hh he.1.1).2
      have h2 := hs _ h1 ⟨by simp,fun j hj => by
        rw [map_smul,smul_eq_mul];exact mul_nonneg hh.le (hw j hj)⟩
      rw [shift_zero,shift] at h2
      unfold gainLeft
      rw [← he.1.2,← hx.2]
      linarith [he.2,mul_nonneg hc.le (norm_nonneg (h • f h))])
  exact he

def container (n : F → E) (b : F → ℝ) := {y | ∀ f, b f ≤ ⟪n f,y⟫}

omit [FiniteDimensional ℝ E] in
lemma extreme_old (H : LeftData T n b s) (hx : Old T n b s x)
    (ha : IsGreatest (derivatives T n b s) 0) (hq : IsGreatest (curvatures T n b s) 0)
    (i : V) : x i ∈ Set.extremePoints ℝ (container n b) := by
  classical
  refine mem_extremePoints_iff_left.mpr ⟨hx.1.2 i,?_⟩
  rintro y hy z hz ⟨p,q,hp,hq',hs,he⟩
  let move : E → V → E := fun a : E => Pi.single i (a-x i)
  have neg (a) (h : a ∈ container n b) (hn : a ≠ x i) : gradient T x (move a) < 0 := by
    apply strict_wall H hx ha hq
    · intro j hj
      have h0 : ⟪n j.2,x j.1⟫ = b j.2 := (mem_walls _ _).mp hj
      rw [B_apply]
      by_cases hi : j.1 = i
      · rw [hi] at h0
        simp only [move,hi,Pi.single_eq_same,inner_sub_right,h0]
        exact sub_nonneg.mpr (h _)
      rw [show move a j.1 = 0 from Pi.single_eq_of_ne hi _,inner_zero_right]
    intro he
    have hz := congrFun he i
    exact hn (by simpa [move,sub_eq_zero] using hz)
  by_contra hn
  have hn' : z ≠ x i := by
    intro h
    have h1 : p • (y-x i) + q • (z-x i) = 0 := by
      rw [smul_sub,smul_sub,sub_add_sub_comm,he,← add_smul,hs,one_smul,sub_self]
    rw [h,sub_self,smul_zero,add_zero] at h1
    exact smul_ne_zero hp.ne' (sub_ne_zero.mpr hn) h1
  have h0 : p • move y + q • move z = 0 := by
    funext j
    by_cases hh : j = i
    · subst j
      simp only [move,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,Pi.zero_apply]
      rw [smul_sub,smul_sub,sub_add_sub_comm,he,← add_smul,hs,one_smul,sub_self]
    simp [move,Pi.single_eq_of_ne hh]
  have hh := congrArg (gradient T x) h0
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_zero] at hh
  exact (add_neg (mul_neg_of_pos_of_neg hp (neg y hy hn))
    (mul_neg_of_pos_of_neg hq' (neg z hz hn'))).ne hh

omit [FiniteDimensional ℝ E] in
/-- With more labels than vertices the double-zero case is impossible. -/
theorem left_vertex_bound (H : LeftData T n b s)
    (ha : IsGreatest (derivatives T n b s) 0) (hq : IsGreatest (curvatures T n b s) 0)
    (hfin : (Set.extremePoints ℝ (container n b)).Finite) :
    Nat.card V ≤ (Set.extremePoints ℝ (container n b)).ncard := by
  obtain ⟨x,_,hx,_,_⟩ := ha.1
  have inj : Function.Injective x := by
    intro i j h
    by_contra hn
    have hf := hx.1.1 i j hn
    rw [h,sub_self,norm_zero] at hf
    linarith [sq_pos_of_pos H.pos]
  rw [← Set.ncard_range_of_injective inj]
  exact Set.ncard_le_ncard (Set.range_subset_iff.mpr (extreme_old H hx ha hq)) hfin

end Separation.Geometry
