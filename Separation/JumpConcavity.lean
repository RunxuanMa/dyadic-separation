import Separation.SquareGrowth
import Mathlib.Analysis.Convex.Slope

/-! # Negative midpoint curvature at the dense end

Write `g(a) = f(a) - K a²`. Concavity of `g` and one upper support at `a = 1`
suffice. For the three masses `(s-w)², s², (s+w)²` use the left secant as
a majorant at the right point. After division by mass squared, the coefficient
of the secant slope is negative near `(s,w) = (1,0)`. This allows a single
endpoint bound on slopes to replace uniform control of all support lines.
-/

noncomputable section
namespace Separation.Square.JumpConcavity
open Filter Topology Set

private def q₂ (s w : ℝ) : ℝ :=
  (6*s^2 - 2*w^2) / ((s-w)^2 * s^2 * (s+w)^2)

private def q₄ (s w : ℝ) : ℝ :=
  (20*s^6 - 10*s^4*w^2 + 8*s^2*w^4 - 2*w^6) / ((s-w)^4 * s^4 * (s+w)^4)

private lemma exact₂ {s w : ℝ} (hw : 0 < w) (hs : w < s) :
    1/(s-w)^2 + 1/(s+w)^2 - 2*(1/s^2) = w^2 * q₂ s w := by
  have hx := sub_pos.mpr hs
  have hy := hw.trans hs
  unfold q₂
  field_simp
  ring

private lemma exact₄ {s w : ℝ} (hw : 0 < w) (hs : w < s) :
    1/(s-w)^4 + 1/(s+w)^4 - 2*(1/s^4) = w^2 * q₄ s w := by
  have hx := sub_pos.mpr hs
  have hy := hw.trans hs
  unfold q₄
  field_simp
  ring

private lemma q₂_cont : ContinuousAt (fun p : ℝ × ℝ => q₂ p.1 p.2) (1, 0) := by
  unfold q₂
  fun_prop (disch := norm_num)

private lemma q₄_cont : ContinuousAt (fun p : ℝ × ℝ => q₄ p.1 p.2) (1, 0) := by
  unfold q₄
  fun_prop (disch := norm_num)

/-- The coefficients of the normalized second difference have fixed signs
near the endpoint. Their limiting values are 20 and -14. -/
private lemma signs {a₀ D U K : ℝ} (ha : a₀ < 1) (hneg : 20*D - 28*U + 8*K < 0) :
    ∃ s₀ κ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ 0 < κ ∧
    ∀ s w : ℝ, 0 < w → s₀ < s-w → s+w < 1 →
      a₀ < (s-w)^2 ∧ 0 < q₄ s w ∧ q₂ s w - s^2 * q₄ s w < 0 ∧
      (D-K+(2*U-2*K)*(s^2-1)) * q₄ s w + (2*U-2*K)*(q₂ s w - s^2 * q₄ s w) < -κ := by
  let κ := -(20*D - 28*U + 8*K)/2
  have hk : 0 < κ := by unfold κ; linarith
  have ca : ContinuousAt (fun p : ℝ × ℝ => (p.1 - p.2)^2) (1,0) := by fun_prop
  have cb : ContinuousAt (fun p : ℝ × ℝ => q₂ p.1 p.2 - p.1^2 * q₄ p.1 p.2) (1,0) :=
    q₂_cont.sub ((continuousAt_fst.pow 2).mul q₄_cont)
  have ce : ContinuousAt (fun p : ℝ × ℝ =>
      (D-K+(2*U-2*K)*(p.1^2-1)) * q₄ p.1 p.2 +
      (2*U-2*K)*(q₂ p.1 p.2 - p.1^2 * q₄ p.1 p.2)) (1,0) :=
    ContinuousAt.add (ContinuousAt.mul (by fun_prop) q₄_cont) (continuousAt_const.mul cb)
  have ev := ((continuousAt_const (y := a₀)).eventually_lt ca (by simpa using ha)).and
    (((continuousAt_const (y := (0:ℝ))).eventually_lt q₄_cont (by norm_num [q₄])).and
    ((cb.eventually_lt (continuousAt_const (y := (0:ℝ))) (by norm_num [q₂, q₄])).and
     (ce.eventually_lt (continuousAt_const (y := -κ)) (by norm_num [q₂, q₄, κ]; linarith))))
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨max (1/2) (1-δ), κ, lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (by linarith), hk, ?_⟩
  intro s w hw hl hr
  apply he (y := (s,w))
  have hδs := (max_lt_iff.mp hl).2
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
  dsimp
  constructor <;> constructor <;> linarith

private def model (K A B x : ℝ) := K + A * (1/x^4) + B * (1/x^2)

private lemma norm_model {K A B x : ℝ} (hx : 0 < x) :
    (K*(x^2)^2 + A + B*x^2) / x^4 = model K A B x := by
  unfold model
  field_simp

private lemma diff_model {K u b s w : ℝ} (hw : 0 < w) (hs : w < s) :
    model K (u-b*s^2) b (s-w) + model K (u-b*s^2) b (s+w) -
      2*model K (u-b*s^2) b s = w^2 * (u * q₄ s w + b*(q₂ s w - s^2 * q₄ s w)) := by
  unfold model
  linear_combination (u-b*s^2) * exact₄ hw hs + b * exact₂ hw hs

/-- An upper bound on the second difference using only two adjoining secants.
The bound uses the value at `s²` and the slope on the interval to its left. -/
private lemma difference {f : ℝ → ℝ} {K s w b : ℝ}
    (hw : 0 < w) (hs : w < s)
    (hl : f (s^2) - K*(s^2)^2 - (f ((s-w)^2) - K*((s-w)^2)^2) = b * (s^2-(s-w)^2))
    (hr : f ((s+w)^2) - K*((s+w)^2)^2 - (f (s^2) - K*(s^2)^2) ≤ b * ((s+w)^2-s^2)) :
    f ((s-w)^2)/(s-w)^4 + f ((s+w)^2)/(s+w)^4 - 2*(f (s^2)/s^4) ≤
      w^2 * ((f (s^2)-K*(s^2)^2) * q₄ s w + b * (q₂ s w - s^2 * q₄ s w)) := by
  have hs' := hw.trans hs
  have hp : 0 < s+w := by positivity
  rw [← diff_model (K := K) hw hs, ← norm_model (sub_pos.mpr hs), ← norm_model hp,
    ← norm_model hs']
  apply sub_le_sub
  · exact add_le_add
      (div_le_div_of_nonneg_right (by linarith only [hl]) (by positivity))
      (div_le_div_of_nonneg_right (by linarith only [hr]) (by positivity))
  · exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith only) (by positivity)) (by norm_num)

/-- A common dense interval and curvature constant for an entire family of
functions. Neither differentiability nor the existence of a limiting optimizer
is required. `D` bounds the endpoint value from above and `2*U` bounds the
endpoint slope from below, with a quadratic remainder. -/
theorem dense_uniform {a₀ D U K : ℝ} (ha : a₀ < 1) (hneg : 20*D - 28*U + 8*K < 0) :
    ∃ s₀ κ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ 0 < κ ∧
    ∀ f : ℝ → ℝ, ConcaveOn ℝ (Ioc a₀ 1) (fun a => f a - K*a^2) → f 1 ≤ D →
      (∀ a ∈ Ioo a₀ 1, f a ≤ f 1 - 2*U*(1-a) + K*(1-a)^2) →
      ∀ s w : ℝ, 0 < w → s₀ < s-w → s+w < 1 →
        f ((s-w)^2)/(s-w)^4 + f ((s+w)^2)/(s+w)^4 ≤ 2*(f (s^2)/s^4) - κ*w^2 := by
  obtain ⟨s₀, κ, h0, h1, hk, hsign⟩ := signs ha hneg
  refine ⟨s₀, κ, h0, h1, hk, ?_⟩
  intro f hc hD hup s w hw hl hr
  obtain ⟨ha', hq, hq', he⟩ := hsign s w hw hl hr
  have hws : w < s := sub_pos.mp (h0.trans hl)
  have hsp := hw.trans hws
  have hxy : (s-w)^2 < s^2 := sq_lt_sq' (by linarith) (by linarith)
  have hyz : s^2 < (s+w)^2 := sq_lt_sq' (by linarith) (by linarith)
  have hz : (s+w)^2 < 1 := by simpa using sq_lt_sq' (by linarith) hr
  have hy := hyz.trans hz
  have hx : (s-w)^2 ∈ Ioc a₀ 1 := ⟨ha', (hxy.trans hy).le⟩
  let g (a : ℝ) := f a - K*a^2
  let b := (g (s^2) - g ((s-w)^2)) / (s^2 - (s-w)^2)
  have hleft : g (s^2) - g ((s-w)^2) = b * (s^2 - (s-w)^2) :=
    (div_mul_cancel₀ _ (sub_pos.mpr hxy).ne').symm
  have hright : g ((s+w)^2) - g (s^2) ≤ b * ((s+w)^2-s^2) :=
    (div_le_iff₀ (sub_pos.mpr hyz)).mp
      (hc.slope_anti_adjacent hx ⟨(ha'.trans hxy).trans hyz, hz.le⟩ hxy hyz)
  have hu := hup (s^2) ⟨ha'.trans hxy, hy⟩
  have hb : 2*U-2*K ≤ b := by
    refine le_trans ?_ (hc.slope_anti_adjacent hx ⟨ha, le_rfl⟩ hxy hy)
    apply (le_div_iff₀ (sub_pos.mpr hy)).mpr
    linarith only [hu]
  have hg : g (s^2) ≤ D-K+(2*U-2*K)*(s^2-1) := by
    unfold g
    linarith only [hu, hD]
  have ht := add_le_add (mul_le_mul_of_nonneg_right hg hq.le)
    (mul_le_mul_of_nonpos_right hb hq'.le)
  have hu' := (difference (f := f) (K := K) hw hws hleft hright).trans
    (mul_le_mul_of_nonneg_left (ht.trans he.le) (sq_nonneg w))
  linarith only [hu']

/-- An endpoint derivative for the unnormalized optimum supplies the required
one-sided upper support for its quadratic adjustment. -/
theorem terminal_bound {a₀ D U K : ℝ} {f : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ioc a₀ 1) (fun a => f a - K*a^2))
    (h1 : f 1 = D)
    (hlim : Tendsto (fun a => (D - f a) / (1 - a)) (𝓝[<] 1) (𝓝 (2*U))) :
    ∀ a ∈ Ioo a₀ 1, f a ≤ f 1 - 2*U*(1-a) + K*(1-a)^2 := by
  subst D
  intro a ha
  have ht : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht' := hlim.sub ((ht.const_add 1).const_mul K)
  have hu : 2*U-K*(1+1) ≤ ((f 1 - K*1^2) - (f a - K*a^2))/(1-a) := by
    apply le_of_tendsto ht'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha.2), self_mem_nhdsWithin]
      with x hax hx
    change a < x at hax
    change x < 1 at hx
    have h := hc.slope_anti_adjacent ⟨ha.1, ha.2.le⟩ ⟨ha.1.trans ha.2, le_rfl⟩ hax hx
    have hx1 := sub_pos.mpr hx
    have h' := (div_le_div_iff₀ hx1 (sub_pos.mpr hax)).mp h
    rw [div_sub' hx1.ne', div_le_div_iff₀ hx1 (sub_pos.mpr ha.2)]
    linarith only [h']
  have he := (le_div_iff₀ (sub_pos.mpr ha.2)).mp hu
  linarith only [he]

/-- Dense-end strong midpoint concavity from a concave correction and the
first-order expansion of the full-mass optimum. -/
theorem dense_curvature {f : ℝ → ℝ} {a₀ D U K : ℝ} (ha : a₀ < 1)
    (hc : ConcaveOn ℝ (Ioc a₀ 1) (fun a => f a - K*a^2)) (h1 : f 1 = D)
    (hlim : Tendsto (fun a => (D - f a) / (1 - a)) (𝓝[<] 1) (𝓝 (2*U)))
    (hneg : 20*D - 28*U + 8*K < 0) :
    ∃ s₀ κ : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ 0 < κ ∧
      ∀ s w : ℝ, 0 < w → s₀ < s-w → s+w < 1 →
        f ((s-w)^2)/(s-w)^4 + f ((s+w)^2)/(s+w)^4 ≤ 2*(f (s^2)/s^4) - κ*w^2 := by
  obtain ⟨s₀, κ, h0, h1', hk, h⟩ := dense_uniform ha hneg
  exact ⟨s₀, κ, h0, h1', hk, h f hc h1.le (terminal_bound hc h1 hlim)⟩

end Separation.Square.JumpConcavity
