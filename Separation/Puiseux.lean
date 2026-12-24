import Separation.ScaleBound

/-! # Convergent real Puiseux parametrization by induction on multiplicity -/
noncomputable section
namespace Separation.Ramification
open Filter Topology Set Polynomial
open scoped Classical

/-- In the positive direction f(t^m) agrees with an analytic germ of positive radius. -/
def Convergent (f : ℝ → ℝ) :=
  ∃ m : ℕ, 0 < m ∧ ∃ g : ℝ → ℝ, AnalyticAt ℝ g 0 ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), f (t^m) = g t

variable {p : Family} {f c : ℝ → ℝ} {k a m : ℕ} {z : ℝ}

lemma undo (hc : AnalyticAt ℝ c 0) (hm : 0 < m)
    (he : Convergent (zoom (fun t => f t - c t) m a)) : Convergent f := by
  obtain ⟨n,hn,g,hg,he⟩ := he
  have hn' := Nat.mul_pos hn hm
  have h : AnalyticAt ℝ (fun t : ℝ => c (t^(n*m))) 0 := by
    have hc' : AnalyticAt ℝ c ((0:ℝ)^(n*m)) := by rw [zero_pow hn'.ne'];exact hc
    exact hc'.comp (f := fun t : ℝ => t^(n*m)) (analyticAt_id.pow _)
  refine ⟨n*m,hn',fun t => c (t^(n*m))+(t^n)^a*g t,
    h.add (((analyticAt_id.pow n).pow a).mul hg),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht hp
  have h0 : 0 < t := hp
  rw [← ht,zoom_eq _ _ _ (pow_pos h0 _),pow_mul]
  ring

lemma by_order (hp : Good p) (hi : Initial p z k) (hf : Follows p f)
    (ht : Tendsto f (𝓝[>] 0) (𝓝 z)) (hz : (p 0).eval z = 0) : Convergent f := by
  induction k using Nat.strong_induction_on generalizing p z f with
  | h k ih =>
    cases k with
    | zero => exact (Nat.lt_irrefl _ (hi.pos hz)).elim
    | succ k =>
      obtain ⟨c,hc,h0,he⟩ := hp.centre hi
      let q := fun t => taylor (c t) (p t)
      let g := fun t => f t - c t
      have hq : Good q := hp.move hc
      have hk : (q 0).coeff (k+1) ≠ 0 := by simpa only [q,h0] using hi.1
      have hl : ∀ i < k+1, (q 0).coeff i = 0 := by simpa only [q,h0] using hi.2
      have hg : Follows q g := by
        filter_upwards [hf,hc.eventually_analyticAt.filter_mono nhdsWithin_le_nhds]
          with t ht hc'
        exact ⟨ht.1.sub hc'.continuousAt,by simpa [q,g,taylor_eval] using ht.2⟩
      have ht' : Tendsto g (𝓝[>] 0) (𝓝 0) := by
        simpa only [h0,sub_self] using ht.sub (hc.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0)))
      obtain ⟨w⟩ := hq.factors
      by_cases h : ∃ i < k+1, w.u i 0 ≠ 0
      · obtain ⟨m,a,hm,_,hw,hn,hd,hr,hu⟩ := face_data w hl he h
        have hG := w.good hm a (a*(k+1))
        have hF := follows_zoom w hm hw hg
        have hB := bounded_zoom hq w hk hm hw hg ht'
        obtain ⟨y,hy,hz'⟩ := hG.lim hn hF hB
        obtain ⟨j,hj⟩ := initial_exists hn y
        exact undo hc hm (ih j (drop hj hd hr hu) hG hj hF hy hz')
      push_neg at h
      refine ⟨1,one_pos,c,hc,?_⟩
      filter_upwards [disappears hq w hk h hg ht'] with t hh
      rw [pow_one]
      exact sub_eq_zero.mp hh

theorem analytic_polynomial (hp : Good p) (hf : Follows p f) (hb : Bounded f)
    (hn : ¬ ∀ᶠ t in 𝓝 (0:ℝ), p t = 0) : Convergent f := by
  obtain ⟨q,hq,h0,hf'⟩ := normalize hp hf hn
  obtain ⟨z,ht,hz⟩ := hq.lim h0 hf' hb
  obtain ⟨k,hk⟩ := initial_exists h0 z
  exact by_order hq hk hf' ht hz

end Separation.Ramification
