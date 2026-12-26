import Jammed.UniformBase

/-! # A sequence with vanishing relative strip width -/

noncomputable section
namespace Jammed.Plane.Uniform
open Filter Topology Refinement Jammed.Population

/-- The populations need only tend to infinity. No monotonicity or
exact relation between successive terms is assumed. -/
structure Scaling (n m p : ℕ → ℕ) (t : ℝ) : Prop where
  large : Tendsto n atTop atTop
  thin : Tendsto (fun i => (p i:ℝ) / Real.sqrt (n i)) atTop (𝓝 0)
  chartLimit : Tendsto (fun i => chart (n i) (m i) (p i)) atTop (𝓝 t)
  enough : ∀ i, Enough (n i) (m i) (p i)
  pos : 0 < t

variable {n m p : ℕ → ℕ} {t : ℝ}

theorem Scaling.sqrt_top (h : Scaling n m p t) :
    Tendsto (fun i => Real.sqrt (n i)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [h.large.eventually (eventually_sqrt_mul zero_lt_one b)] with i hi
  simpa only [one_mul] using hi

theorem Scaling.side_limit (h : Scaling n m p t) :
    Tendsto (fun i => (m i:ℝ)/Real.sqrt (n i)) atTop (𝓝 t) := by
  have hh := (h.chartLimit.sub (h.thin.const_mul alpha)).sub
    (tendsto_const_nhds.div_atTop (a := 1/L) h.sqrt_top)
  rw [mul_zero,sub_zero,sub_zero] at hh
  apply hh.congr'
  refine Eventually.of_forall fun i => ?_
  change ((m i:ℝ)+alpha*p i+1/L)/Real.sqrt (n i) - alpha*(p i/Real.sqrt (n i))
    - 1/L/Real.sqrt (n i) = (m i:ℝ)/Real.sqrt (n i)
  ring

private theorem product_ratio (a b n : ℝ) (hn : 0 ≤ n) :
    a/Real.sqrt n*(b/Real.sqrt n) = a*b/n := by
  rw [div_mul_div_comm,← sq,Real.sq_sqrt hn]

private theorem linear_ratio (a n : ℝ) (hn : 0 ≤ n) :
    a/Real.sqrt n/Real.sqrt n = a/n := by rw [div_div,← sq,Real.sq_sqrt hn]

theorem Scaling.area (h : Scaling n m p t) :
    Tendsto (fun i => (m i:ℝ)^2/n i) atTop (𝓝 (t^2)) :=
  (h.side_limit.pow 2).congr' (Eventually.of_forall fun i =>
    by rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg (n i))])

theorem Scaling.edge (h : Scaling n m p t) :
    Tendsto (fun i => (m i:ℝ)/n i) atTop (𝓝 0) :=
  (h.side_limit.div_atTop h.sqrt_top).congr' (Eventually.of_forall fun i =>
    linear_ratio (m i) (n i) (Nat.cast_nonneg _))

theorem Scaling.strips (h : Scaling n m p t) :
    Tendsto (fun i => (E (m i) (p i):ℝ)/n i) atTop (𝓝 0) := by
  have he := (((h.side_limit.mul h.thin).const_mul 16).add
    ((h.thin.mul h.thin).const_mul 2)).add ((h.thin.div_atTop h.sqrt_top).const_mul 2)
  simp only [mul_zero,zero_add] at he
  apply he.congr'
  refine Eventually.of_forall fun i => ?_
  simp only [product_ratio _ _ _ (Nat.cast_nonneg (n i)),linear_ratio _ _ (Nat.cast_nonneg (n i)),E]
  push_cast
  ring

end Jammed.Plane.Uniform
