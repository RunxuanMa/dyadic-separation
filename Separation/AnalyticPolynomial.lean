import Separation.Nash
import Mathlib.Algebra.Polynomial.Taylor

/-! # Moving the centre of a multiple root analytically
All analyticity assertions are real analytic at a point, with positive radius
of convergence. A family has bounded degree even when its degree drops at zero. -/
noncomputable section
namespace Separation.Ramification
open Filter Topology Set Polynomial
open scoped Classical

abbrev Family := ℝ → ℝ[X]
structure Good (p : Family) : Prop where
  bounded : ∃ N : ℕ, ∀ t, (p t).natDegree < N
  coeff : ∀ i, AnalyticAt ℝ (fun t => (p t).coeff i) 0

variable {p : Family} {k : ℕ} {z : ℝ}
def value (p : Family) (z : ℝ × ℝ) := (p z.1).eval z.2

lemma Good.analytic (h : Good p) (b : ℝ) : AnalyticAt ℝ (value p) (0,b) := by
  obtain ⟨N,hN⟩ := h.bounded
  let g (i : ℕ) (z : ℝ × ℝ) := (p z.1).coeff i * z.2^i
  have ha (i) : AnalyticAt ℝ (g i) (0,b) :=
    ((h.coeff i).comp (f := Field.fst (X := ℝ) (Y := ℝ)) (Field.fst.analyticAt ((0:ℝ),b))).mul
      ((Field.snd.analyticAt ((0:ℝ),b)).pow i)
  have hh (S : Finset ℕ) : AnalyticAt ℝ (fun z => ∑ i ∈ S, g i z) (0,b) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact analyticAt_const
    | @insert i S hi ih => simp only [Finset.sum_insert hi];exact (ha i).add ih
  exact (hh (Finset.range N)).congr (Eventually.of_forall fun y => (eval_eq_sum_range' (hN y.1) y.2).symm)

lemma Good.hasse (h : Good p) (m : ℕ) : Good (fun t => hasseDeriv m (p t)) := by
  obtain ⟨N,hN⟩ := h.bounded
  refine ⟨⟨N,fun t => (natDegree_hasseDeriv_le _ _).trans_lt
    (lt_of_le_of_lt (Nat.sub_le _ _) (hN t))⟩,fun i => ?_⟩
  simp only [hasseDeriv_coeff]
  exact analyticAt_const.mul (h.coeff _)

lemma Good.move (h : Good p) {c : ℝ → ℝ} (hc : AnalyticAt ℝ c 0) :
    Good (fun t => taylor (c t) (p t)) := by
  obtain ⟨N,hN⟩ := h.bounded
  refine ⟨⟨N,fun t => by rw [natDegree_taylor];exact hN t⟩,fun i => ?_⟩
  simp only [taylor_coeff]
  exact ((h.hasse i).analytic (c 0)).comp (f := fun t => (t,c t)) (analyticAt_id.prod hc)

def Initial (p : Family) (z : ℝ) (k : ℕ) :=
  (taylor z (p 0)).coeff k ≠ 0 ∧ ∀ i < k, (taylor z (p 0)).coeff i = 0

lemma initial_exists (h : p 0 ≠ 0) (z : ℝ) : ∃ k, Initial p z k := by
  have he : ∃ k, (taylor z (p 0)).coeff k ≠ 0 := by
    by_contra! h'
    exact h ((taylor_eq_zero ..).mp (Polynomial.ext fun i => by rw [h',coeff_zero]))
  exact ⟨Nat.find he,Nat.find_spec he,fun _ h => not_ne_iff.mp (Nat.find_min he h)⟩

lemma Initial.pos (h : Initial p z k) (he : (p 0).eval z = 0) : 0 < k := by
  by_contra! hk
  exact h.1 (by rw [Nat.eq_zero_of_le_zero hk,taylor_coeff_zero,he])

lemma hasse_next (q : ℝ[X]) (k : ℕ) :
    derivative (hasseDeriv k q) = (k+1) • hasseDeriv (k+1) q := by
  have hh := LinearMap.congr_fun (hasseDeriv_comp (R := ℝ) 1 k) q
  simpa only [LinearMap.comp_apply,hasseDeriv_one,LinearMap.smul_apply,Nat.choose_one_right,
    Nat.add_comm 1] using hh

lemma Good.centre (h : Good p) (hi : Initial p z (k+1)) :
    ∃ c : ℝ → ℝ, AnalyticAt ℝ c 0 ∧ c 0 = z ∧
      ∀ᶠ t in 𝓝 (0:ℝ), (taylor (c t) (p t)).coeff k = 0 := by
  have hz : value (fun t => hasseDeriv k (p t)) (0,z) = 0 :=
    (taylor_coeff z _ k).symm.trans (hi.2 k (Nat.lt_succ_self k))
  have hv : (derivative (hasseDeriv k (p 0))).eval z ≠ 0 := by
    rw [hasse_next,eval_smul,← taylor_coeff,nsmul_eq_mul]
    exact mul_ne_zero (by positivity) hi.1
  obtain ⟨c,hc,h0,he,_⟩ := Field.implicit_zero ((h.hasse k).analytic z) hz
    ((hasseDeriv k (p 0)).hasDerivAt z) hv
  exact ⟨c,hc,h0,he.mono fun t ht => (taylor_coeff (c t) _ k).trans ht⟩

lemma Good.from_plane (p : Field.PlanePoly) :
    Good (fun t => p.map (Field.atPoint t)) := by
  refine ⟨⟨p.natDegree+1,fun t => natDegree_map_le.trans_lt (by omega)⟩,fun i => ?_⟩
  simp only [coeff_map]
  exact Field.Term.analytic (u := (p.coeff i).val) (p.coeff i).property 0

end Separation.Ramification
