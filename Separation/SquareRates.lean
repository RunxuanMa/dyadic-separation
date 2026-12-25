import Separation.Param
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Reading the order of a motion from a regular or square-root chart

The distance in the product includes the change of the spacing itself.
This handles even a constant maximizing row without a nonzero-velocity
hypothesis. A smooth scalar readout prevents a root from cancelling.
-/

noncomputable section
namespace Separation.Square
open Filter Topology Real

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {s : ℝ}

def motion (s : ℝ) (P : ℝ → E) (h : ℝ) :=
  dist (s+h, P (s+h)) (s, P s)

private lemma bound {f : E → F} {p : E} (hf : DifferentiableAt ℝ f p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, dist (f x) (f p) ≤ C * dist x p := by
  obtain ⟨C,hC,he⟩ := hf.isBigO_sub.exists_pos
  exact ⟨C,hC,he.bound.mono fun x h => by simpa only [dist_eq_norm] using h⟩

lemma shifted (s : ℝ) : Tendsto (fun h : ℝ => s+h) (𝓝[>] 0) (𝓝 s) := by
  simpa using (tendsto_const_nhds (x := s)).add
    (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0)))

theorem regular_motion {P : ℝ → E} (hp : DifferentiableAt ℝ P s) :
    TwoSided (motion s P) (exponent 0) := by
  obtain ⟨C,hC,h⟩ := bound hp
  refine ⟨1,max 1 C,one_pos,lt_max_of_lt_left one_pos,?_⟩
  filter_upwards [(shifted s).eventually h,self_mem_nhdsWithin] with t ht ht'
  have pos : 0 < t := ht'
  have he : dist (s+t) s = t := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos pos]
  change dist (P (s+t)) (P s) ≤ C * dist (s+t) s at ht
  rw [he] at ht
  rw [motion,Prod.dist_eq,show exponent 0 = 1 by norm_num [exponent],Real.rpow_one]
  simp only [he,one_mul]
  exact ⟨le_max_left _ _,max_le (le_mul_of_one_le_left pos.le (le_max_left _ _))
    (ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) pos.le))⟩

def lifted {E : Type*} (f : ℝ → ℝ) (Y : ℝ × ℝ → E) (t : ℝ) :=
  Y (t,√(f t))

/-- Each square-root chart has a linear-scale radicand and a smooth
inverse for its new coordinate. No assertion on its score is used. -/
theorem root_motion {f : ℝ → ℝ} {c : ℝ} {Y : ℝ × ℝ → E}
    (hz : f s = 0) (hc : 0 < c) (hd : HasDerivAt f c s)
    (hy : DifferentiableAt ℝ Y (s,0))
    {D : ℝ × E → ℝ} (hr : DifferentiableAt ℝ D (s,Y (s,0)))
    (he : ∀ t u, D (t,Y (t,u)) = u) :
    TwoSided (motion s (lifted f Y)) (exponent 1) := by
  have ht := shifted s
  have hu : Tendsto (fun h : ℝ => √(f (s+h))) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def,hz] using (hd.continuousAt.tendsto.comp ht).sqrt
  have hp := ht.prodMk_nhds hu
  obtain ⟨L,hL,hL'⟩ := bound hy
  obtain ⟨M,hM,hM'⟩ := bound hr
  have hq : Tendsto (fun h : ℝ => f (s+h) / h) (𝓝[>] 0) (𝓝 c) := by
    have hh := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (show 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 from nhdsGT_le_nhdsNE _)
    simpa [hz,smul_eq_mul,div_eq_inv_mul] using hh
  let K := max 1 (√(c+1))
  refine ⟨√(c/2) / M,max 1 (L*K),by positivity,lt_max_of_lt_left one_pos,?_⟩
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  filter_upwards [hp.eventually hL', (ht.prodMk_nhds
    (hy.continuousAt.tendsto.comp hp)).eventually hM', self_mem_nhdsWithin,
    hq.eventually_const_lt (half_lt_self hc),hq.eventually_lt_const (lt_add_one c),
    hid.eventually_lt_const one_pos] with h h1 h2 h3 h4 h5 h6
  have pos : 0 < h := h3
  have e : dist (s+h) s = h := by rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos pos]
  have e' : dist (√(f (s+h))) 0 = √(f (s+h)) := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sqrt_nonneg _)]
  have hl := Real.sqrt_le_sqrt ((lt_div_iff₀ pos).mp h4).le
  have hu' := Real.sqrt_le_sqrt ((div_lt_iff₀ pos).mp h5).le
  rw [Real.sqrt_mul (by positivity)] at hl
  rw [Real.sqrt_mul (by positivity)] at hu'
  have hh : h ≤ √h := by nlinarith [Real.sq_sqrt pos.le,Real.sqrt_nonneg h]
  simp only [Function.comp_apply,he,Prod.dist_eq,e,e'] at h1 h2
  rw [motion,show exponent 1 = 1 / 2 by norm_num [exponent],← Real.sqrt_eq_rpow]
  simp only [lifted,hz,sqrt_zero,Prod.dist_eq,e]
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ hM,mul_comm _ M]
    exact hl.trans h2
  · have hu'' : max h (√(f (s+h))) ≤ K * √h :=
      max_le (hh.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_left _ _)))
        (hu'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)))
    refine max_le (hh.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) (le_max_left _ _))) ?_
    exact (h1.trans (mul_le_mul_of_nonneg_left hu'' hL.le)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end Separation.Square
