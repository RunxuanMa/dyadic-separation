import Separation.Selections
import Separation.Continuation

/-! # Finite Nash decomposition on a real parameter line
The equation active on a branch may have multiple roots. Differentiate in the
dependent variable until the chosen root becomes simple. -/
noncomputable section
namespace Separation.Field
open Filter Topology Set Signs Polynomial Geometry
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma implicit_zero {u : ℝ × ℝ → ℝ} {x y v : ℝ}
    (ha : AnalyticAt ℝ u (x,y)) (he : u (x,y) = 0)
    (hd : HasDerivAt (fun t => u (x,t)) v y) (hv : v ≠ 0) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g x ∧ g x = y ∧
      (∀ᶠ t in 𝓝 x, u (t,g t) = 0) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), u z = 0 → g z.1 = z.2 := by
  let l := fst (X := ℝ) (Y := ℝ)
  let r := snd (X := ℝ) (Y := ℝ)
  let F := fun z : ℝ × ℝ => (z.1,u z)
  have hf : AnalyticAt ℝ F (x,y) := (l.analyticAt _).prod ha
  let A := fderiv ℝ F (x,y)
  have hA : HasFDerivAt F A (x,y) := hf.hasStrictFDerivAt.hasFDerivAt
  have h1 : l.comp A = l := hA.fst.unique l.hasFDerivAt
  have h2 : (A (0,1)).2 = v := by
    have h : HasDerivAt (fun t : ℝ => (x,t)) (0,1) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact (hA.snd.comp_hasDerivAt y h).unique hd
  have hi : Function.Injective A := by
    apply (injective_iff_map_eq_zero A).mpr
    rintro ⟨z,t⟩ h
    have hz : z = 0 := by
      have hh := DFunLike.congr_fun h1 (z,t)
      rw [ContinuousLinearMap.comp_apply,h,map_zero] at hh
      exact hh.symm
    subst z
    have h' := congrArg Prod.snd (show t • A (0,1) = 0 by
      rw [← map_smul]; simpa using h)
    have ht := (mul_eq_zero.mp (show t*v = 0 by simpa [h2] using h')).resolve_right hv
    subst t
    rfl
  have hs : Function.Surjective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp hi
  obtain ⟨H,hh,hl,hr⟩ := inverse_analytic hf hf.hasStrictFDerivAt ⟨hi,hs⟩
  have e0 : F (x,y) = (x,0) := Prod.ext rfl he
  have e1 := hl.self_of_nhds
  rw [e0] at hh hr e1
  let i := ContinuousLinearMap.inl ℝ ℝ ℝ
  refine ⟨fun t => (H (t,0)).2,(r.analyticAt _).comp (f := H ∘ i) (hh.comp (f := i) (i.analyticAt x)),
    congrArg Prod.snd e1,?_,?_⟩
  · filter_upwards [(i.continuous.tendsto x).eventually hr] with t ht
    have h : (H (t,0)).1 = t := congrArg Prod.fst ht
    have h' : u (H (t,0)) = 0 := congrArg Prod.snd ht
    exact (congrArg u (show (t,(H (t,0)).2) = H (t,0) from Prod.ext h.symm rfl)).trans h'
  filter_upwards [hl] with z hz h0
  rw [show F z = (z.1,0) from Prod.ext rfl h0] at hz
  exact congrArg Prod.snd hz

lemma Term.power {u : E → ℝ} (h : Term E u) (n : ℕ) : Term E (fun x => u x ^ n) := by
  induction n with
  | zero => simp only [pow_zero];exact .const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma Term.analytic {u : E → ℝ} (h : Term E u) (x : E) : AnalyticAt ℝ u x := by
  induction h with
  | const => exact analyticAt_const
  | lin L => exact L.analyticAt _
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k

abbrev PlanePoly := Polynomial (polys ℝ)

def graphEval (p : PlanePoly) (z : ℝ × ℝ) := (p.map (atPoint z.1)).eval z.2

lemma graphTerm (p : PlanePoly) : Term (ℝ × ℝ) (graphEval p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : graphEval (p+q) = fun z => graphEval p z + graphEval q z := by
      funext z
      rw [graphEval,Polynomial.map_add,eval_add]
      rfl
    rw [e]
    exact hp.add hq
  | monomial n a =>
    have e : graphEval (monomial n a) = fun z => a.val z.1 * z.2^n := by
      funext z
      rw [graphEval,map_monomial,eval_monomial]
      rfl
    rw [e]
    exact (Term.pre a.property (fst (X := ℝ) (Y := ℝ))).mul
      (Term.power (.lin (snd (X := ℝ) (Y := ℝ))) n)

variable {f : ℝ → ℝ}

/-- A single-valued graph must use a nontrivial equation at every point. -/
lemma Graph.equations (h : Graph f) :
    ∃ S : Finset PlanePoly, ∀ x, ∃ p ∈ S, p.map (atPoint x) ≠ 0 ∧ graphEval p (x,f x) = 0 := by
  obtain ⟨S,hS⟩ := eliminate h
  have hu (i : S) := splitTerm (E := ℝ) (f := i.val.val) i.val.property
  choose p hp using hu
  refine ⟨Finset.univ.image p,fun x => ?_⟩
  by_contra! hn
  have h' : ∀ᶠ t in 𝓝[>] (f x), ∀ i : S,
      Real.sign (i.val.val (x,t)) = Real.sign (i.val.val (x,f x)) := by
    apply eventually_all.mpr
    intro i
    simp_rw [← hp i]
    by_cases he : (p i).map (atPoint x) = 0
    · simp [he]
    have hr := hn (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i)) he
    exact ((side_sign he (f x)).1).mono fun t ht => ht.trans (nonroot hr).1
  obtain ⟨t,ht,he⟩ := (h'.and self_mem_nhdsWithin).exists
  have hx : f x = t := (hS (x,t) (x,f x) (fun i hi => ht ⟨i,hi⟩)).mpr rfl
  exact (show f x < t from he).ne hx


lemma regular_piece (h : Graph f) (p : PlanePoly) :
    ∀ᶠ x in cofinite, p.map (atPoint x) ≠ 0 → graphEval p (x,f x) = 0 → AnalyticAt ℝ f x := by
  induction e : p.degree using WellFoundedLT.induction generalizing p with
  | ind n ih =>
    subst n
    by_cases hp : p = 0
    · simp [hp]
    have hd := ih _ (degree_derivative_lt hp) _ rfl
    have hz := h.along (P := fun x y => graphEval p (x,y) = 0)
      (Formula.eq (graphTerm p) (.const 0))
    filter_upwards [hd,h.continuity,hz.partition] with x hD hc ha hn he
    by_cases hq : ((p.map (atPoint x)).derivative).eval (f x) = 0
    · apply hD
      · rw [← derivative_map]
        exact (derivative_right hn he).1
      rwa [graphEval,← derivative_map]
    obtain ⟨g,hg,_,_,hu⟩ := implicit_zero ((graphTerm p).analytic (x,f x)) he
      ((p.map (atPoint x)).hasDerivAt (f x)) hq
    have ht : Tendsto (fun t => (t,f t)) (𝓝 x) (𝓝 (x,f x)) := tendsto_id.prodMk_nhds hc
    exact hg.congr ((ha.and (ht.eventually hu)).mono fun t h => h.2 (h.1.mpr he))

theorem Graph.nash (h : Graph f) : ∀ᶠ x in cofinite, AnalyticAt ℝ f x := by
  obtain ⟨S,hS⟩ := h.equations
  have he : ∀ᶠ x in cofinite, ∀ p ∈ S,
      p.map (atPoint x) ≠ 0 → graphEval p (x,f x) = 0 → AnalyticAt ℝ f x :=
    (S.eventually_all).mpr fun p _ => regular_piece h p
  filter_upwards [he] with x hh
  obtain ⟨p,hp,hn,hz⟩ := hS x
  exact hh p hp hn hz

theorem Graph.nash_block [FiniteDimensional ℝ E] {g : ℝ → E} (h : Graph g) :
    ∀ᶠ x in cofinite, AnalyticAt ℝ g x := by
  let b := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  have h' : ∀ᶠ x in cofinite, ∀ i, AnalyticAt ℝ (fun t => b (g t) i) x :=
    eventually_all.mpr fun i => (h.linear ((ContinuousLinearMap.proj i).comp
      b.toContinuousLinearMap)).nash
  filter_upwards [h'] with x hx
  have he : AnalyticAt ℝ (fun t => b (g t)) x := analyticAt_pi_iff.mpr hx
  simpa [Function.comp_def] using (b.symm.toContinuousLinearMap.analyticAt _).comp he

end Separation.Field
