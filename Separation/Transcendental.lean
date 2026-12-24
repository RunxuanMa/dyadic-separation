import Separation.AlgebraicWalls

/-! # Regularity at every transcendental parameter -/
noncomputable section
namespace Separation.Ground
open Polynomial Real Filter Topology Signs
open scoped Classical

def atReal (t : ℝ) := eval₂RingHom incl t
lemma at_real (t : ℝ) (p : K[X]) : atReal t p = (p.map incl).eval t :=
  eval₂_eq_eval_map incl
lemma at_var (t : ℝ) : atReal t X = t := eval₂_X _ _
lemma at_const (t : ℝ) (a : K) : atReal t (C a) = incl a := eval₂_C _ _

lemma rational (q : ℚ) : IsAlgebraic ℚ (q:ℝ) := by
  simpa using (show IsIntegral ℚ (algebraMap ℚ ℝ q) from isIntegral_algebraMap).isAlgebraic

lemma root_alg {p : K[X]} (hp : p ≠ 0) {s : ℝ} (h : atReal s p = 0) :
    IsAlgebraic ℚ s := by
  have ha : IsAlgebraic K s := ⟨p,hp,h⟩
  exact (isIntegral_trans (R := ℚ) s ha.isIntegral).isAlgebraic

variable {P : (K[X] →+* ℝ) → Prop} {s : ℝ} {f : ℝ → ℝ}

theorem stable (h : Test C P) (hs : ¬ IsAlgebraic ℚ s) :
    ∀ᶠ t in 𝓝 s, P (atReal t) = P (atReal s) := by
  obtain ⟨S,hS⟩ := h
  have hh : ∀ᶠ t in 𝓝 s, ∀ p ∈ S, sign (atReal t p) = sign (atReal s p) := by
    apply (S.eventually_all).mpr
    intro p _
    by_cases hp : p = 0
    · simp [hp]
    have hn : atReal s p ≠ 0 := fun he => hs (root_alg hp he)
    simp_rw [at_real] at hn ⊢
    have hc := ((p.map incl).hasDerivAt s).continuousAt
    rcases hn.lt_or_gt with h|h
    · exact (hc.eventually (gt_mem_nhds h)).mono fun _ ht =>
        (sign_of_neg ht).trans (sign_of_neg h).symm
    exact (hc.eventually (lt_mem_nhds h)).mono fun _ ht =>
      (sign_of_pos ht).trans (sign_of_pos h).symm
  exact hh.mono fun t he => hS _ _ (at_const t) (at_const s) he

lemma isolated (h : Test C P) (he : ∀ x, P (atReal x) ↔ x = s) : IsAlgebraic ℚ s := by
  by_contra hn
  have hh := (stable h hn).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi s))
  obtain ⟨t,ht,hg⟩ := (hh.and self_mem_nhdsWithin).exists
  exact (show s < t from hg).ne' ((he _).mp (ht.mpr ((he s).mpr rfl)))

theorem OverK.specialize (h : OverK f) (hs : IsAlgebraic ℚ s) : IsAlgebraic ℚ (f s) := by
  let a : K := ⟨s,mem_algebraicClosure_iff.mpr hs⟩
  apply isolated (h C (C a) X)
  intro x
  rw [at_var,at_const]
  exact eq_comm

lemma OverK.tests (h : OverK f) (r : K) :
    Test C (fun x : K[X] →+* ℝ => f (x X) < incl r) ∧
    Test C (fun x : K[X] →+* ℝ => incl r < f (x X)) := by
  have hh := h (C.comp (C (R := K))) (C X) X
  constructor
  · have he := real (ι := C) (R := fun (x : K[X] →+* ℝ) y => f (x X) = y ∧ y < x (C r))
      (hh.conj (lt _ _ _))
    exact he.congr fun x hx => by simp [hx r]
  have he := real (ι := C) (R := fun (x : K[X] →+* ℝ) y => f (x X) = y ∧ x (C r) < y)
    (hh.conj (lt _ _ _))
  exact he.congr fun x hx => by simp [hx r]

theorem OverK.continuous (h : OverK f) (hs : ¬ IsAlgebraic ℚ s) : ContinuousAt f s := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
    let r : K := ⟨(q:ℝ),mem_algebraicClosure_iff.mpr (rational q)⟩
    have hh := stable (h.tests r).2 hs
    simp only [at_var] at hh
    exact hh.mono fun _ he => hq.trans (he.mpr hq')
  intro a ha
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn ha
  let r : K := ⟨(q:ℝ),mem_algebraicClosure_iff.mpr (rational q)⟩
  have hh := stable (h.tests r).1 hs
  simp only [at_var] at hh
  exact hh.mono fun _ he => lt_trans (he.mpr hq) hq'

abbrev Bivariate := Polynomial (Polynomial K)
def val (p : Bivariate) (z : ℝ × ℝ) := (p.map (atReal z.1)).eval z.2

lemma recover (x : K[X][X] →+* ℝ) (p : Bivariate) :
    p.eval₂ (x.comp C) (x X) = x p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add,hp,hq,map_add]
  | monomial i c => rw [← C_mul_X_pow_eq_monomial,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X,map_mul,map_pow];rfl

lemma OverK.vanish (h : OverK f) (hs : ¬ IsAlgebraic ℚ s) (p : Bivariate)
    (hp : val p (s,f s) = 0) : ∀ᶠ t in 𝓝 s, val p (t,f t) = 0 := by
  have ht : Test C (fun x : K[X] →+* ℝ => ∃ y, f (x X) = y ∧ p.eval₂ x y = 0) := by
    apply real
    apply (h (C.comp C) (C X) X).conj
    exact (eq _ p 0).congr fun x _ => by rw [recover,map_zero]
  have he := stable ht hs
  simp [at_var,eval₂_eq_eval_map] at he
  exact he.mono fun _ e => e.mpr hp


lemma OverK.equation (h : OverK f) (s : ℝ) :
    ∃ p : Bivariate, p.map (atReal s) ≠ 0 ∧ val p (s,f s) = 0 := by
  obtain ⟨S,hS⟩ := h (C.comp C : K →+* Bivariate) (C X) X
  by_contra! hn
  let g := fun t => eval₂RingHom (atReal s) t
  have hg (t : ℝ) : Fixes (C.comp C) (g t) := fun r =>
    (eval₂_C _ _).trans (at_const s r)
  have he : ∀ᶠ t in 𝓝[>] (f s), ∀ p ∈ S, sign (g t p) = sign (g (f s) p) := by
    apply (S.eventually_all).mpr
    intro p _
    change ∀ᶠ t in 𝓝[>] (f s), sign (p.eval₂ (atReal s) t) = sign (p.eval₂ (atReal s) (f s))
    simp_rw [eval₂_eq_eval_map]
    by_cases hq : p.map (atReal s) = 0
    · simp [hq]
    exact ((side_sign hq (f s)).1).mono fun _ hh => hh.trans (nonroot (hn p hq)).1
  obtain ⟨t,ht,hh⟩ := (he.and self_mem_nhdsWithin).exists
  have e := hS _ _ (hg t) (hg _) ht
  have e1 (t : ℝ) : g t (C X) = s := (eval₂_C _ _).trans (at_var s)
  have e2 (t : ℝ) : g t X = t := eval₂_X _ _
  simp only [e1,e2] at e
  exact (show f s < t from hh).ne (e.mpr trivial)

lemma val_analytic (p : Bivariate) (z : ℝ × ℝ) : AnalyticAt ℝ (val p) z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : val (p+q) = val p + val q := by
      funext z
      rw [val,Polynomial.map_add,eval_add]
      rfl
    rw [he];exact hp.add hq
  | monomial i a =>
    have he : val (monomial i a) = fun z => (a.map incl).eval z.1 * z.2^i := by
      funext z
      rw [val,map_monomial,eval_monomial,at_real]
    have ha : AnalyticAt ℝ (fun z : ℝ × ℝ => (a.map incl).eval z.1) z := by
      generalize a.map incl = q
      induction q using Polynomial.induction_on' with
      | add p q hp hq => simp only [eval_add];exact hp.add hq
      | monomial j c =>
        simp only [eval_monomial]
        exact analyticAt_const.mul ((Field.fst.analyticAt z).pow j)
    rw [he]
    exact ha.mul ((Field.snd.analyticAt z).pow i)

theorem OverK.analytic (h : OverK f) (hs : ¬ IsAlgebraic ℚ s) : AnalyticAt ℝ f s := by
  obtain ⟨p,hp,hz⟩ := h.equation s
  induction e : p.degree using WellFoundedLT.induction generalizing p with
  | ind n ih =>
    subst n
    by_cases hq : (derivative (p.map (atReal s))).eval (f s) = 0
    · apply ih _ (degree_derivative_lt (show p ≠ 0 from fun he => hp (by simp [he])))
        (derivative p) _ _ rfl
      · rw [← derivative_map]
        exact (derivative_right hp hz).1
      rwa [val,← derivative_map]
    obtain ⟨g,hg,_,_,hu⟩ := Field.implicit_zero (val_analytic p (s,f s)) hz
      ((p.map (atReal s)).hasDerivAt (f s)) hq
    have ht : Tendsto (fun t => (t,f t)) (𝓝 s) (𝓝 (s,f s)) :=
      tendsto_id.prodMk_nhds (h.continuous hs)
    exact hg.congr (((h.vanish hs p hz).and (ht.eventually hu)).mono fun _ h => h.2 h.1)

theorem algebraic_partition (h : OverK f) (hg : Field.Graph f) :
    ∃ S : Set ℝ, S.Finite ∧ (∀ x ∈ S, IsAlgebraic ℚ x) ∧
      ∀ x ∉ S, AnalyticAt ℝ f x := by
  refine ⟨_,eventually_cofinite.mp hg.nash,fun _ hx => by_contra fun hn =>
    hx (h.analytic hn),fun _ hx => not_not.mp hx⟩

end Separation.Ground
