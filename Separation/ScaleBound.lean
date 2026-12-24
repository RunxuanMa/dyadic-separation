import Separation.NewtonEdge

/-! # An a priori bound for every continuous branch under the Newton substitution
The high terms after division by the old root to the kth power tend to the
first nonzero coefficient. This estimate prevents escape to infinity. -/
noncomputable section
namespace Separation.Ramification
open Filter Topology Polynomial
open scoped Classical
variable {p : Family} {m a k N : ℕ} {f : ℝ → ℝ}

def lo (N k : ℕ) := (Finset.range N).filter (· < k)
def high (N k : ℕ) (p : ℝ[X]) (y : ℝ) :=
  ∑ i ∈ Finset.range N with ¬ i < k, p.coeff i * y^(i-k)

lemma split_eq {p : ℝ[X]} (h : p.natDegree < N) {y : ℝ} (he : p.eval y = 0) (k : ℕ) :
    (∑ i ∈ lo N k, p.coeff i * y^i) + high N k p y * y^k = 0 := by
  rw [← he,eval_eq_sum_range' h,← Finset.sum_filter_add_sum_filter_not (Finset.range N) (· < k),high,
    Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel (le_of_not_gt (Finset.mem_filter.mp hi).2)]

lemma high_lim (h : Good p) (hd : ∀ t, (p t).natDegree < N) (hk : (p 0).coeff k ≠ 0)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => high N k (p t) (f t)) (𝓝[>] 0) (𝓝 ((p 0).coeff k)) := by
  have hl : k < N := (le_natDegree_of_ne_zero hk).trans_lt (hd 0)
  have e : high N k (p 0) 0 = (p 0).coeff k := by
    rw [high,Finset.sum_eq_single k]
    · simp
    · intro i hi hn
      have := (Finset.mem_filter.mp hi).2
      rw [zero_pow (by omega : i-k ≠ 0),mul_zero]
    intro hi
    exact (hi (by simp [hl])).elim
  rw [← e]
  exact tendsto_finset_sum _ fun i _ =>
    (((h.coeff i).continuousAt.tendsto).mono_left nhdsWithin_le_nhds).mul (hf.pow _)

lemma disappears (h : Good p) (w : Factors p) (hk : (p 0).coeff k ≠ 0)
    (hz : ∀ i < k, w.u i 0 = 0) (hf : Follows p f) (ht : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), f t = 0 := by
  have hh := (high_lim h w.deg hk ht).eventually (isOpen_ne.mem_nhds hk)
  filter_upwards [hh,hf,w.eqn.filter_mono nhdsWithin_le_nhds] with t hn he hq
  have e := split_eq (w.deg t) he.2 k
  rw [Finset.sum_eq_zero (fun i hi => by
    rw [hq,w.unit i (hz _ (Finset.mem_filter.mp hi).2)];simp),zero_add] at e
  by_contra hv
  exact mul_ne_zero hn (pow_ne_zero k hv) e

lemma cauchy_low {q : ℝ[X]} {y b : ℝ} (he :
    (∑ i ∈ lo N (k+1), q.coeff i * y^i) + b * y^(k+1) = 0) (hy : 1 ≤ |y|) :
    |b| * |y| ≤ ∑ i ∈ lo N (k+1), |q.coeff i| := by
  apply le_of_mul_le_mul_right _ (pow_pos (by linarith : 0 < |y|) k)
  rw [mul_assoc,← pow_succ',← abs_pow,← abs_mul,eq_neg_of_add_eq_zero_right he,
    abs_neg,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy
    (Nat.le_of_lt_succ (Finset.mem_filter.mp hi).2)) (abs_nonneg _)

def zoom (f : ℝ → ℝ) (m a : ℕ) (t : ℝ) := f (t^m) / t^a

lemma zoom_eq (f : ℝ → ℝ) (m a : ℕ) {t : ℝ} (ht : 0 < t) :
    t^a * zoom f m a t = f (t^m) := mul_div_cancel₀ _ (pow_ne_zero _ ht.ne')

lemma follows_zoom (w : Factors p) (hm : 0 < m) (hw : Fits w m a (a*k)) (hf : Follows p f) :
    Follows (w.scale m a (a*k)) (zoom f m a) := by
  filter_upwards [w.eval_scaled hm hw,(pos_pow hm).eventually hf,self_mem_nhdsWithin]
    with t he ht hp
  have hn : 0 < t := hp
  refine ⟨(ht.1.comp (f := fun t : ℝ => t^m) (continuousAt_id.pow m)).div
    (continuousAt_id.pow a) (pow_ne_zero a hn.ne'),?_⟩
  apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero (a*k) hn.ne')
  rw [he,zoom_eq _ _ _ hn,ht.2]

lemma bounded_zoom (h : Good p) (w : Factors p) (hk : (p 0).coeff (k+1) ≠ 0)
    (hm : 0 < m) (hw : Fits w m a (a*(k+1))) (hf : Follows p f)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 0)) : Bounded (zoom f m a) := by
  let q := w.scale m a (a*(k+1))
  let b (t : ℝ) := high w.N (k+1) (p (t^m)) (f (t^m))
  let L (t : ℝ) := ∑ i ∈ lo w.N (k+1), |(q t).coeff i|
  have hh : Tendsto b (𝓝[>] 0) (𝓝 ((p 0).coeff (k+1))) :=
    (high_lim h w.deg hk ht).comp (pos_pow hm)
  have hl : Tendsto L (𝓝[>] 0) (𝓝 (L 0)) := tendsto_finset_sum _ fun i _ =>
    (((w.good hm a (a*(k+1))).coeff i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).abs
  let C := |(p 0).coeff (k+1)| / 2
  have hc : 0 < C := half_pos (abs_pos.mpr hk)
  refine ⟨max 1 ((L 0+1)/C),?_⟩
  filter_upwards [w.scaled hm hw,(pos_pow hm).eventually hf,self_mem_nhdsWithin,
    hh.abs.eventually_const_lt (half_lt_self (abs_pos.mpr hk)),
    hl.eventually_lt_const (lt_add_one _)] with t he ht' hp hb hu
  have hn : 0 < t := hp
  let y := zoom f m a t
  have e : (∑ i ∈ lo w.N (k+1), (q t).coeff i * y^i) + b t * y^(k+1) = 0 := by
    apply (mul_eq_zero.mp _).resolve_left (pow_ne_zero (a*(k+1)) hn.ne')
    rw [mul_add,Finset.mul_sum]
    refine Eq.trans ?_ (split_eq (w.deg (t^m)) ht'.2 (k+1))
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc,show q = w.scale m a (a*(k+1)) from rfl,he,mul_assoc,← mul_pow,show t^a*y = _ from zoom_eq f m a hn]
    rw [mul_left_comm,pow_mul,← mul_pow,show t^a*y = _ from zoom_eq f m a hn]
  rcases le_total |y| 1 with hy|hy
  · exact hy.trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  rw [le_div_iff₀ hc,mul_comm]
  exact ((mul_le_mul_of_nonneg_right (le_of_lt hb) (abs_nonneg y)).trans
    (cauchy_low e hy)).trans hu.le

end Separation.Ramification
