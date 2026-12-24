import Separation.Field

/-! # The score, feasibility and the right trace as ordered-field formulas -/
noncomputable section
namespace Separation.Field
open Geometry Distance Filter Topology Set
open scoped RealInnerProductSpace Classical
variable {X E V F : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype V] [Fintype F] [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    {f g : X → ℝ} {P Q : X → Prop}
    (T : Finset (V × V)) (n : F → E) (b : F → ℝ)

abbrev fst {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : X × Y →L[ℝ] X := ContinuousLinearMap.fst ℝ X Y
abbrev snd {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : X × Y →L[ℝ] Y := ContinuousLinearMap.snd ℝ X Y
abbrev atSite (i : V) : (V → E) →L[ℝ] E := ContinuousLinearMap.proj i

omit [FiniteDimensional ℝ E] in
theorem feasible (x : X →L[ℝ] (V → E)) (hf : Term X f) (hg : Term X g) :
    Formula (fun z => RealFeas n b (f z) (x z) (g z)) := by
  unfold RealFeas
  apply Formula.conj
  · apply Formula.finite
    intro i
    apply Formula.finite
    intro j
    exact (Formula.fact (i ≠ j)).imp (.le (hf.add hg) (Term.norm_sq ((D (i,j)).comp x)))
  apply Formula.finite
  intro i
  apply Formula.finite
  intro w
  exact Formula.le (.const _) (.lin ((B n (i,w)).comp x))

omit [FiniteDimensional ℝ E] in
lemma tube (x y : X →L[ℝ] (V → E)) (hf : Term X f) :
    Formula (fun z => 0 < f z → dist (x z) (y z) < f z) := by
  have h : Formula (fun z => ∀ i, ‖x z i-y z i‖^2 < f z ^ 2) := by
    apply Formula.finite
    intro i
    exact Formula.lt (Term.norm_sq ((atSite i).comp (x-y))) hf.sq
  apply ((Formula.lt (.const 0) hf).imp h).congr
  intro z
  apply forall_congr'
  intro hz
  rw [dist_pi_lt_iff hz]
  apply forall_congr'
  intro i
  rw [dist_eq_norm,sq_lt_sq₀ (norm_nonneg _) hz.le]

theorem trace (x : X →L[ℝ] (V → E)) (t : X →L[ℝ] ℝ) :
    Formula (fun z => x z ∈ Trace n b ((t z)^2)) := by
  have h : Formula (fun z => ∀ r : ℝ, 0 < r → ∃ y : V → E,
      (∃ h : ℝ, 0 < h ∧ RealFeas n b ((t z)^2) y h) ∧ (0 < r → dist (x z) y < r)) := by
    apply Formula.all
    apply Formula.imp
    · exact Formula.lt (.const 0) (.lin (snd (X := X) (Y := ℝ)))
    apply Formula.proj
    apply Formula.conj
    · apply Formula.proj
      apply Formula.conj
      · exact Formula.lt (.const 0) (.lin (snd (X := (X × ℝ) × (V → E)) (Y := ℝ)))
      let a := fst (X := X) (Y := ℝ)
      let b₁ := fst (X := X × ℝ) (Y := V → E)
      let c := fst (X := (X × ℝ) × (V → E)) (Y := ℝ)
      let y := snd (X := X × ℝ) (Y := V → E)
      exact feasible n b (y.comp c)
        (Term.sq (.lin (((t.comp a).comp b₁).comp c)))
        (.lin (snd (X := (X × ℝ) × (V → E)) (Y := ℝ)))
    let a := fst (X := X) (Y := ℝ)
    let b₁ := fst (X := X × ℝ) (Y := V → E)
    exact tube ((x.comp a).comp b₁) (snd (X := X × ℝ) (Y := V → E))
      (.lin ((snd (X := X) (Y := ℝ)).comp b₁))
  apply h.congr
  intro z
  rw [Trace,Metric.mem_closure_iff]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro hr
  simp only [Set.mem_setOf_eq,hr,true_implies]

omit [FiniteDimensional ℝ E] in
theorem score_graph (x : X →L[ℝ] (V → E)) (r : X →L[ℝ] ℝ) :
    Formula (fun z => score T (x z) = r z) := by
  have h : Formula (fun z => ∃ d : V × V → ℝ,
      (∀ e, 0 ≤ d e ∧ (d e)^2 = ‖D e (x z)‖^2) ∧ (∑ e ∈ T, d e) = r z) := by
    apply Formula.proj
    apply Formula.conj
    · apply Formula.finite
      intro e
      let p : (X × (V × V → ℝ)) →L[ℝ] ℝ := (atSite (E := ℝ) e).comp (snd (X := X) (Y := V × V → ℝ))
      exact (Formula.le (.const 0) (.lin p)).conj
        (.eq (Term.sq (.lin p)) (Term.norm_sq (((D e).comp x).comp (fst (X := X) (Y := V × V → ℝ)))))
    exact Formula.eq (Term.sum T (fun e (z : X × (V × V → ℝ)) => z.2 e) fun e =>
      .lin ((atSite (E := ℝ) e).comp (snd (X := X) (Y := V × V → ℝ)))) (.lin (r.comp (fst (X := X) (Y := V × V → ℝ))))
  apply h.congr
  intro z
  constructor
  · rintro ⟨d,hd,he⟩
    have he' : d = fun e => ‖D e (x z)‖ := funext fun e =>
      (sq_eq_sq₀ (hd e).1 (norm_nonneg _)).mp (hd e).2
    rw [he'] at he
    exact he
  exact fun h => ⟨fun e => ‖D e (x z)‖,fun _ => ⟨norm_nonneg _,rfl⟩,h⟩

end Separation.Field
